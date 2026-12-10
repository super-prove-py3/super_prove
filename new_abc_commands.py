import sys
import os
import pyabc
from . import par
import tempfile
import shutil
from . import redirect
import optparse
import pyaig

from contextlib import contextmanager

def read_cmd(args):
    if len(args)==2:
        par.read_file_quiet(args[1])
    else:
        par.read_file()
    return 0

pyabc.add_abc_command(read_cmd, "ZPython", "/rf", 0)

def chdir_cmd(args):
    os.chdir( args[1] )
    return 0

pyabc.add_abc_command(chdir_cmd, "ZPython", "/cd", 0)

def pwd_cmd(args):
    print(os.getcwd())
    return 0

pyabc.add_abc_command(pwd_cmd, "ZPython", "/pwd", 0)

def ls_cmd(args):
    os.system("ls " + " ".join(args[1:]))
    return 0

pyabc.add_abc_command(ls_cmd, "ZPython", "/ls", 0)

pushd_temp_stack = []

def pushdtemp_cmd(args):
    tmpdir = tempfile.mkdtemp()
    pushd_temp_stack.append( (os.getcwd(), tmpdir) )
    os.chdir(tmpdir)
    return 0
    
pyabc.add_abc_command(pushdtemp_cmd, "ZPython", "/pushdtemp", 0)

def popdtemp_cmd(args):
    prev, temp = pushd_temp_stack.pop()
    os.chdir(prev)
    shutil.rmtree(temp, ignore_errors=True)
    return 0
    
pyabc.add_abc_command(popdtemp_cmd, "ZPython", "/popdtemp", 0)

pushredirect_stack = []

def push_redirect_cmd(args):
    
    if len(args) > 1:
        dest = open(args[1], 'w')
    else:
        dest = redirect.null_file
    
    fdout = redirect.start_redirect( dest, sys.stdout)
    pushredirect_stack.append( (sys.stdout, fdout) )
    
    fderr = redirect.start_redirect( dest, sys.stderr)
    pushredirect_stack.append( (sys.stderr, fderr) )
    
    return 0
    
pyabc.add_abc_command(push_redirect_cmd, "ZPython", "/pushredirect", 0)

def pop_redirect_cmd(args):
    
    err, fderr = pushredirect_stack.pop()
    redirect.end_redirect(err, fderr)
 
    out, fdout = pushredirect_stack.pop()
    redirect.end_redirect(out, fdout)
    
    return 0
    
pyabc.add_abc_command(pop_redirect_cmd, "ZPython", "/popredirect", 0)

def print_aiger_result(args):
    status = pyabc.prob_status()
    
    if status==1:
        print(0)
    elif status==0:
        print(1)
    else:
        print(2)
    
    return 0
    
pyabc.add_abc_command(print_aiger_result, "ZPython", "/print_aiger_result", 0)

@contextmanager
def temp_filename():

    with tempfile.NamedTemporaryFile(delete=False) as file:
        name = file.name

    try:
        yield name
    finally:
        os.unlink(name)

def drop_plain_outputs(aig_filename):
    """ In AIGER 1.9, the outputs are not properties when the file has bad-state properties.
        Removes them from a binary AIGER file. """

    with open(aig_filename, 'rb') as f:
        data = f.read()

    lines = data.split(b'\n', 1)
    header = lines[0].split()
    if header[0] != b'aig' or len(header) < 7:
        return
    M, I, L, O, A, B = [ int(x) for x in header[1:7] ]
    C, J, F = ( [ int(x) for x in header[7:10] ] + [0, 0, 0] )[:3]
    if O == 0 or B == 0:
        return

    pos = len(lines[0]) + 1
    def next_line():
        nonlocal pos
        end = data.index(b'\n', pos)
        line = data[pos:end]
        pos = end + 1
        return line

    latches = [ next_line() for _ in range(L) ]
    [ next_line() for _ in range(O) ]
    rest = [ next_line() for _ in range(B + C) ]
    justice = [ next_line() for _ in range(J) ]
    rest += justice + [ next_line() for _ in range(sum( int(n) for n in justice ) + F) ]

    # skip the binary AND gates
    start = pos
    for _ in range(2*A):
        while data[pos] & 0x80:
            pos += 1
        pos += 1
    ands = data[start:pos]

    symbols = data[pos:].split(b'\n')
    for i, line in enumerate(symbols):
        if line == b'c':
            break
        if line.startswith(b'o'):
            symbols[i] = None
    symbols = [ line for line in symbols if line is not None ]

    print('Warning: ignoring %d plain outputs because the file has bad-state properties'%O, file=sys.stderr)

    header[4] = b'0'
    with open(aig_filename, 'wb') as f:
        f.write(b' '.join(header) + b'\n' + b''.join( line + b'\n' for line in latches + rest ) + ands + b'\n'.join(symbols))

def aiger_latch_inits(aig_filename):
    """ Returns the reset value of each latch of an AIGER file: 0, 1, or None when uninitialised. """
    with open(aig_filename, 'rb') as f:
        header = f.readline().split()
        I, L = int(header[2]), int(header[3])
        if header[0] == b'aag':
            for i in range(I):
                f.readline()
        inits = []
        for i in range(L):
            line = f.readline().split()
            lhs = int(line.pop(0)) if header[0] == b'aag' else 2*(I + 1 + i)
            init = int(line[1]) if len(line) > 1 else 0
            inits.append( init if init in (0, 1) else None if init == lhs else init )
    return inits

def aiger_properties(aig):
    """ Returns the properties of an AIGER file: its bad-state properties, or its outputs without a bad section. """
    bad = list( aig.get_po_fanins_by_type(pyaig.AIG.BAD_STATES) )
    return bad if bad else list( aig.get_po_fanins_by_type(pyaig.AIG.OUTPUT) )

def cex_witness(aig, aig_filename):
    """ Returns the failing property and the AIGER witness of the current counterexample. """

    cex = pyabc.cex_get()
    if cex is None:
        return 0, []

    po = cex.po()

    with temp_filename() as name:
        pyabc.run_command('write_cex -a %s'%name)
        with open(name, 'r') as f:
            witness = [ line.strip() for line in f.read().splitlines() if set(line.strip()) <= set('01x') ]
    while witness and not witness[-1]:
        witness.pop()

    # write_cex -a prints 1 for uninitialised latches. Take their values from the counterexample.
    uninit = [ init is None for init in aiger_latch_inits(aig_filename) ]
    values = iter(par.undc_init)
    if witness and len(witness[0]) == len(uninit) and len(par.undc_init) == sum(uninit):
        witness[0] = ''.join( next(values) if u else w for u, w in zip(uninit, witness[0]) )

    return po, witness

def replays(aig, aig_filename, po, witness):
    """ Checks that the witness satisfies the constraints and reaches property po. """
    try:
        latches = [ int(c) for c in witness[0] ]
        if any( init is not None and init != v for init, v in zip(aiger_latch_inits(aig_filename), latches) ):
            return False
        simulation = pyaig.simulate(aig, latches, [ [ int(c) for c in line ] for line in witness[1:] ])
        constraints = list( aig.get_po_fanins_by_type(pyaig.AIG.CONSTRAINT) )
        return all( values[c] == 1 for values in simulation for c in constraints ) and simulation[-1][aiger_properties(aig)[po]] == 1
    except Exception:
        return False

def bmc_witness(aig, aig_filename):
    """ Searches for a counterexample on the original model and returns its witness. """
    par.read_file_quiet(os.path.basename(aig_filename))
    pyabc.run_command('bmc3')
    if pyabc.cex_get() is None:
        return 0, []
    par.unmap_cex()
    return cex_witness(aig, aig_filename)

@contextmanager
def replace_report_result(write_cex=False, bmc_depth=False, aig_filename=None):
    
    def report_result(po, result):
        
        print("REPORT RESULT: ", po, result)

        witness = None

        if write_cex and result == 1 and aig_filename:
            try:
                aig = pyaig.read_aiger(aig_filename)
            except Exception:
                aig = None
            if aig:
                po, witness = cex_witness(aig, aig_filename)
                # Some engines give no counterexample, for example when the model simplifies to
                # combinational logic. Others give one that fails to replay.
                if not replays(aig, aig_filename, po, witness):
                    po, witness = bmc_witness(aig, aig_filename)
        
        print("%d"%result, file=stdout)
        print("b%d"%po, file=stdout)

        if witness is not None:
            for line in witness:
                print(line, file=stdout)
        elif write_cex:
            with temp_filename() as name:
                pyabc.run_command('write_cex -a %s'%name)
                with open(name, 'r') as f:
                    stdout.write(f.read())
                        
        print(".", file=stdout)
        
    def report_liveness_result(po, result):
        
        print("REPORT RESULT: ", po, result)
        
        print("%d"%result, file=stdout)
        print("j%d"%po, file=stdout)
        print(".", file=stdout)

    def report_bmc_depth(depth):
        
        print("REPORT BMC DEPTH:", depth)

        if bmc_depth:
            print("u%d"%depth, file=stdout)
    
    with redirect.save_stdout() as stdout:
        
        old_report_result = par.report_result
        par.report_result = report_result
        
        #old_report_liveness_result = par.report_liveness_result
        par.report_liveness_result = report_liveness_result

        old_report_bmc_depth = par.report_bmc_depth
        par.report_bmc_depth = report_bmc_depth
        
        try:
            yield stdout
        finally:
            par.report_result = old_report_result
            #~ par.report_liveness_result = report_liveness_result
            par.report_bmc_depth = old_report_bmc_depth

def proof_command_wrapper_internal(prooffunc, category_name, command_name, change, multi=False, write_cex=False, bmc_depth=False, do_reporting=True):

    def wrapper(argv):
        
        usage = "usage: %prog [options] <aig_file>"
    
        parser = optparse.OptionParser(usage, prog=command_name)
    
        parser.add_option("-n", "--no_redirect", dest="noisy", action="store_true", default=False, help="don't redirect output")
        parser.add_option("-r", "--redirect", dest="redirect", default=None, help="redirect output to file")
        parser.add_option("-d", "--current_dir", dest="current_dir", action="store_true", default=False, help="stay in current directory")

        options, args = parser.parse_args(argv)
        
        if len(args) != 2:
            parser.print_usage()
            return 0
            
        if options.noisy and options.redirect:
            print('error: options -n/--no_redirect and -r/--redirect are mutually exclusive')
            return 0
            
        aig_filename = os.path.abspath(args[1])

        with replace_report_result(write_cex=write_cex, bmc_depth=bmc_depth, aig_filename=None if multi else os.path.basename(aig_filename)) as old_stdout:

            if options.redirect:
                pyabc.run_command('/pushredirect %s'%options.redirect)
            elif not options.noisy:
                pyabc.run_command('/pushredirect')
                
            if not options.current_dir:
                pyabc.run_command('/pushdtemp')
                
            try:
                basename = os.path.basename( aig_filename )
                shutil.copyfile(aig_filename, basename)
                aig_filename = basename

                if not multi:
                    drop_plain_outputs(aig_filename)

                result = prooffunc(aig_filename, old_stdout)
                
                par.cex_list = []
            except:
                import traceback
                traceback.print_exc()
                result = None

            if do_reporting and not multi:

                if result=="SAT":
                    par.report_result(0,1)
                elif result=="UNSAT":
                    par.report_result(0,0)
                elif type(result)==list and len(result)>0 and result[0] == "SAT":
                    par.report_result(0,1)
                elif type(result)==list and len(result)>0 and result[0] == "UNSAT":
                    par.report_result(0,0)
                else:
                    par.report_result(0,2)

            if not options.current_dir:
                pyabc.run_command('/popdtemp')

            if not options.noisy:
                pyabc.run_command('/popredirect')
                
        return 0
    
    pyabc.add_abc_command(wrapper, category_name, command_name, change)

def proof_command_wrapper(prooffunc, category_name, command_name, change, multi=False, write_cex=False, bmc_depth=False):
    def pf(aig_filename, old_stdout):
        par.read_file_quiet(aig_filename)
        return prooffunc()
    return proof_command_wrapper_internal(pf, category_name, command_name, change, multi, write_cex, bmc_depth)

def super_prove():
    return par.sp(check_trace=True)

proof_command_wrapper(super_prove,  'HWMCC', '/super_prove_aiger',  0, write_cex=True, bmc_depth=False)
proof_command_wrapper(par.simple,  'HWMCC', '/simple_aiger',  0, write_cex=True, bmc_depth=True)
proof_command_wrapper(par.mp,  'HWMCC', '/multi_prove_aiger',  0, write_cex=True, bmc_depth=False, multi=True)

def simple_liveness_prooffunc(aig_filename, old_stdout):

    try:
        from . import liveness
    except:
        import traceback
        traceback.print_exc()

    from pyaig import utils

    def simplify(aiger_in, aiger_out):
        print('SIMPLIFY: start simplify', aiger_in, aiger_out)
        
        with liveness.temp_file_names(2, suffix='.aig') as tmp:

            saved = utils.save_po_info(aiger_in, tmp[0])
            
            par.read_file_quiet(tmp[0])
            
            par.pre_simp()
            
            pyabc.run_command( 'write_aiger %s'%tmp[1] )

            utils.restore_po_info( saved, tmp[1], aiger_out )
            
            print('SIMPLIFY: ended simplify')

            return True
        
    def report_result(id, res):
        
        if res and 'result' in res:
            result = res['result']
            if result=='proved':
                par.report_liveness_result(id, 0)
                return True
            elif result=='failed':
                par.report_liveness_result(id, 1)
                return True
            
        return False

    def super_prove(aiger_filename):

        par.read_file_quiet(aiger_filename)

        result = par.sp()

        if result=="SAT":
            return {'result':'failed'}
        elif result=="UNSAT":
            return {'result':'proved'}
        elif type(result)==list and len(result)>0 and result[0] == "SAT":
            return {'result':'failed'}
        elif type(result)==list and len(result)>0 and result[0] == "UNSAT":
            return {'result':'proved'}
        else:
            return {'result':'unknwon'}

    try:
        liveness.run_niklas_multi(aig_filename, simplify=simplify, report_result=report_result, super_prove=super_prove)
    except:
        import traceback
        traceback.print_exc()

proof_command_wrapper_internal( simple_liveness_prooffunc, "HWMCC", "/simple_liveness_aiger", 0, multi=True)

@contextmanager
def frame_done_callback(callback):
    old_callback = pyabc.set_frame_done_callback(callback)
    try:
        yield
    finally:
        pyabc.set_frame_done_callback(old_callback)

def bmcs_prooffunc(aig_filename, old_stdout):
    
    def callback(frame, po, result):
        
        if result == 0:
            par.report_bmc_depth(frame)

        print('callback: ', frame, po, result)

    pyabc.run_command('read "%s"'%aig_filename)
    pyabc.run_command('&get')

    with frame_done_callback(callback):
        pyabc.run_command('&bmcs -g')

    status = pyabc.prob_status()

    if status == pyabc.SAT:
        return 'SAT'
    elif status == pyabc.UNSAT:
        return 'UNSAT'
    else:
        return 'UNKNOWN'


proof_command_wrapper_internal( bmcs_prooffunc, "HWMCC", "/bmcs_aiger", 0, multi=False, bmc_depth=True, write_cex=True)


def super_deep(aig_filename, old_stdout):

    import pyaig
    from . import par_client
    from collections import defaultdict

    def bmcs_engine(aig_filename, old_stdout):

        def callback(frame, po, result):
            
            if result == 0:
                par_client.send_progress(po, 1, frame, fout=old_stdout)
                old_stdout.flush()

        pyabc.run_command('read_aiger "%s"'%aig_filename)
        pyabc.run_command('&get')

        with frame_done_callback(callback):
            pyabc.run_command('&bmcs -g')

        status = pyabc.prob_status()

        if status == pyabc.UNSAT:
            par_client.send_json(dict(prop_no=0, status='UNSAT'), fout=old_stdout)

        if status == pyabc.SAT:
            with temp_filename() as fname:
                pyabc.run_command('write_cex -a %s'%fname)
                with open(fname, 'r') as fin:
                    cex = fin.read().split('\n')[:-1]
            
            par_client.send_json(dict(prop_no=0, status='SAT', cex=cex), fout=old_stdout)

    def run_bmcs(aig_filename):

        with redirect.save_stdout() as prev_stdout:
            with redirect.redirect(src=sys.stdout):
                with redirect.redirect(src=sys.stderr):
                    bmcs_engine(aig_filename, prev_stdout)

        os._exit(0)

    engines = [
        ( 'pdr', ['abc', '-b', '-c', '&st; &put; pdr ; send_status'] ),
        ( 'bmc3', ['abc', '-b', '-c', '&st; &put; bmc3 -a'] ),
        ( ',bmc', ['bip', ',bmc', '-no-logo', '@@'] ),
    ]
        
    aig1 = pyaig.read_aiger(aig_filename)

    bug_free_depth = -1
    
    armin_limit = os.getenv("ARMIN_LIMIT_BUG_FREE_DEPTH")
    bug_free_depth_limit = int(armin_limit) if armin_limit and int(armin_limit) > 0 else None

    printable_types = set([
        par_client.par_engine.bug_free_depth,
        par_client.par_engine.property_result,
        par_client.par_engine.json_result,
        par_client.par_engine.start_result,
        par_client.par_engine.abort_result
    ])

    simplified_uids = set()

    with temp_filename() as simplified_aig, par_client.make_splitter() as s:

        for name, args in engines:
            s.fork_handler( par_client.executable_engine(s.loop, aig1, name, args) )
        
        s.fork_handler( par_client.forked_engine(s.loop, "&bmcs", lambda : run_bmcs(aig_filename) ) )

        def simplify():

            with redirect.redirect(src=sys.stdout):
                with redirect.redirect(src=sys.stderr):
                    par.read_file_quiet(aig_filename)
                    par.pre_simp()
                    pyabc.run_command('write_aiger %s'%simplified_aig)

            return simplified_aig

        simplifier_id = s.fork_one( simplify )


        for uid, res in s:

            if type(res) in printable_types:
                print(uid, res)

            if uid == simplifier_id and res == simplified_aig:

                s.fork_handler( par_client.forked_engine(s.loop, "&bmcs-simplified", lambda : run_bmcs(simplified_aig) ) )
                
                aig2 = pyaig.read_aiger(simplified_aig)
                for name, args in engines:
                    s.fork_handler( par_client.executable_engine(s.loop, aig2, name + '-simplified', args) )

            if type(res) == par_client.par_engine.bug_free_depth:
                
                if res.depth > bug_free_depth:
                    if armin_limit is None or bug_free_depth <= bug_free_depth_limit:
                        print('u%d'%res.depth, file=old_stdout)
                    bug_free_depth = res.depth

            elif type(res) == par_client.par_engine.property_result:

                if res.result == 'failed':
        
                    if res.engine.endswith('-simplified') or res.engine.startswith(',bmc'):
                        continue

                    print('1', file=old_stdout)
                    print('b0', file=old_stdout)
                    print('\n'.join(res.cex), file=old_stdout)
                    print('.', file=old_stdout)
                    break

                elif res.result == 'proved':
                    print('0', file=old_stdout)
                    print('b0', file=old_stdout)
                    print('.', file=old_stdout)
                    break

            elif type(res) == par_client.par_engine.json_result:

                if res.json['status'] == 'SAT':
        
                    if res.engine.endswith('-simplified') or res.engine.startswith(',bmc'):
                        continue

                    print('1', file=old_stdout)
                    print('b0', file=old_stdout)
                    print('\n'.join(res.json['cex']), file=old_stdout)
                    print('.', file=old_stdout)
                    break

                elif res.json['status'] == 'UNSAT':
                    print('0', file=old_stdout)
                    print('b0', file=old_stdout)
                    print('.', file=old_stdout)
                    break

    os._exit(0)


proof_command_wrapper_internal( super_deep, "HWMCC", "/super_deep_aiger", 0, multi=False, bmc_depth=False, write_cex=True, do_reporting=False)
