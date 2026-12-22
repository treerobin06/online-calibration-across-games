"""Actual process-level negative tests in private temp copies; no edits to inputs."""
import hashlib,json,pathlib,shutil,subprocess,sys,tempfile
from verify_v58_slice_sub_001 import PINS
HERE=pathlib.Path(__file__).resolve().parent
def main():
 with tempfile.TemporaryDirectory() as td:
    dest=pathlib.Path(td).joinpath('sprint','v4','runs','test')
    dest.mkdir(parents=True)
    code='verify_v58_slice_sub_001.py'
    for name in [code,'CERT.json']:shutil.copyfile(HERE/name,dest/name)
    for name in PINS:
        end=dest.parent/name;end.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(HERE.parent/name,end)
    results={}
    def run(key,good,reason):
        p=subprocess.run([sys.executable,'-B',str(dest/code)],capture_output=True)
        if (p.returncode==0)!=good or reason.encode() not in p.stdout+p.stderr:raise RuntimeError(key)
        results[key]=p.returncode
    run('positive_control',True,'"status":"PASS"')
    cp=dest/'CERT.json';orig=cp.read_bytes();cp.unlink()
    run('missing_live_cert',False,'FileNotFoundError')
    j=json.loads(orig);j['phi_L']['coeff']=[0]*len(j['phi_L']['coeff']);cp.write_text(json.dumps(j))
    run('zero_phi_in_live_cert',False,'killing point counterexample')
    cp.write_bytes(orig)
    k='upstream_proofs/v58_slice_16_25_ref_PROOFS.md'
    # Only the disposable copy is touched.
    local=dest.parent/k;local.write_bytes(local.read_bytes()+b'\n')
    run('modified_upstream_copy',False,'upstream bytes')
    print(json.dumps(results,sort_keys=True))
if __name__=='__main__':main()
