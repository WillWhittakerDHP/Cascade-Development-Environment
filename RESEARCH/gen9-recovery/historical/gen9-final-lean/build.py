import sys,os,re,subprocess,glob
src,out=sys.argv[1],sys.argv[2]
home=os.path.expanduser('~/.cascade')
N=home+'/lab-work/N/NATIVE/LEAN'
BIN=glob.glob(home+'/runtime-home/toolchains/lean-4.35.0-*/bin')[0]
lp=[out]+[p+'/.lake/build/lib/lean' for p in glob.glob(N+'/.lake/packages/*')]
env=dict(os.environ,LEAN_PATH=':'.join(lp))
mods={}
for f in glob.glob(src+'/**/*.lean',recursive=True):
    m=os.path.relpath(f,src)[:-5].replace('/','.')
    imps=re.findall(r'^import\s+(\S+)',open(f).read(),re.M)
    mods[m]=(f,imps)
done=set();order=[]
def visit(m):
    if m in done or m not in mods: return
    done.add(m)
    for i in mods[m][1]: visit(i)
    order.append(m)
for m in sorted(mods): visit(m)
ok=True
for m in order:
    f=mods[m][0]; o=out+'/'+m.replace('.','/')+'.olean'
    os.makedirs(os.path.dirname(o),exist_ok=True)
    if m=='Cascade' and os.path.exists(o):
        print('ok   Cascade (cached)'); continue
    r=subprocess.run([BIN+'/lean','-o',o,f],env=env,capture_output=True,text=True)
    errs=[l for l in (r.stdout+r.stderr).splitlines() if 'error' in l]
    print(('ok  ' if r.returncode==0 else 'FAIL'),m,len(errs),flush=True)
    if r.returncode: 
        print('\n'.join((r.stdout+r.stderr).splitlines()[:8])); ok=False
print('ALL OK' if ok else 'SOME FAILED')
