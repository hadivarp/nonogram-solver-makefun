import*as f from'fs'
const E=process.env,I=E.MAKEFUN_INPUT_DIR??'/input',O=E.MAKEFUN_OUTPUT_DIR??'/output'
const TOTAL=4e5,IT=1,EVERY=5,CL=x=>x<.02?.02:x>.98?.98:x
const SOLVE=(W,H,R,C,BUD,DMP)=>{
let S=W+H,N=W>H?W:H,M=(N>>1)+2,w1=(N+1)*(M+1),wk=0,IX=[],BK=[]
for(let l=0;l<S;l++){let n=l<H?W:H,a=new Int32Array(n)
for(let i=0;i<n;i++)a[i]=l<H?l*W+i:l-H+i*W
IX.push(a);BK.push(l<H?R[l]:C[l-H])}
let F=new Uint8Array(w1),RN=new Int32Array(N+2),EM=new Uint8Array(N+2),MK=new Uint8Array(N),PB=new Uint8Array(N),ST=new Int32Array(w1),IQ=new Uint8Array(S)
let BW=new Float64Array(w1),FW=new Float64Array(w1),DF=new Float64Array(N+2),SE=new Float64Array(N+2),PP=new Float64Array(N+2),OU=new Float64Array(N)
let G1=W*H,MR=new Float64Array(G1),MC=new Float64Array(G1),WF=new Float64Array(G1),BE=new Float64Array(G1)
const PRE=(g,ix,n)=>{RN[n]=0;EM[n]=1
for(let i=n-1;i>=0;i--){let v=g[ix[i]]
RN[i]=v&2?RN[i+1]+1:0
EM[i]=v&1?EM[i+1]:0}}
const LINE=(g,ix,b)=>{
let n=ix.length,m=b.length,w=m+1
wk++
PRE(g,ix,n)
for(let i=n;i>=0;i--)for(let j=m;j>=0;j--){let r=0
if(j==m)r=EM[i]
else if(i<n){r=g[ix[i]]&1&&F[(i+1)*w+j]&1?1:0
if(!r){let e=i+b[j]
if(e<=n&&RN[i]>=b[j]&&(e==n||g[ix[e]]&1))r=F[(e==n?n:e+1)*w+j+1]&1}}
F[i*w+j]=r}
if(!F[0])return 0
MK.fill(0,0,n)
let sp=0
ST[sp++]=0;F[0]|=2
while(sp){let k=ST[--sp],i=(k/w)|0,j=k%w
if(j==m){for(let t=i;t<n;t++)MK[t]|=1
continue}
if(i>=n)continue
let q=(i+1)*w+j
if(g[ix[i]]&1&&F[q]&1){MK[i]|=1
if(!(F[q]&2))F[q]|=2,ST[sp++]=q}
let e=i+b[j]
if(e<=n&&RN[i]>=b[j]&&(e==n||g[ix[e]]&1)){let x=(e==n?n:e+1)*w+j+1
if(F[x]&1){for(let t=i;t<e;t++)MK[t]|=2
if(e<n)MK[e]|=1
if(!(F[x]&2))F[x]|=2,ST[sp++]=x}}}
let ch=1
for(let t=0;t<n;t++){let o=g[ix[t]],v=o&MK[t]
if(!v)return 0
if(v!=o)g[ix[t]]=v,ch=2}
return ch}
const PROP=(g,sd)=>{
IQ.fill(0)
let Q=[],h=0
for(let l of sd)if(!IQ[l])IQ[l]=1,Q.push(l)
while(h<Q.length){let l=Q[h++]
IQ[l]=0
let ix=IX[l],n=ix.length
for(let t=0;t<n;t++)PB[t]=g[ix[t]]
let r=LINE(g,ix,BK[l])
if(!r)return 0
if(r==2)for(let t=0;t<n;t++)if(g[ix[t]]!=PB[t]){let o=l<H?H+t:t
if(!IQ[o])IQ[o]=1,Q.push(o)}}
return 1}
// Weighted count of a line's arrangements: every cell carries a prior from the perpendicular
// direction. Weight products ignore the mask (feasibility is gated by EM/RN) so one fixed cell
// cannot zero every product through them. Writes P(filled) into OU.
const MARG=(g,ix,b)=>{
let n=ix.length,m=b.length,w=m+1
wk++
PRE(g,ix,n)
SE[n]=1;PP[n]=1
for(let i=n-1;i>=0;i--){let p=WF[ix[i]]
SE[i]=(1-p)*SE[i+1];PP[i]=p*PP[i+1]}
for(let i=n;i>=0;i--)for(let j=m;j>=0;j--){let r=0
if(j==m)r=EM[i]?SE[i]:0
else if(i<n){if(g[ix[i]]&1)r+=(1-WF[ix[i]])*BW[(i+1)*w+j]
let e=i+b[j]
if(e<=n&&RN[i]>=b[j]){let bw=PP[i]/PP[e]
r+=bw*(e==n?(j+1==m?1:0):(g[ix[e]]&1?(1-WF[ix[e]])*BW[(e+1)*w+j+1]:0))}}
BW[i*w+j]=r}
let T=BW[0]
if(!T)return 0
for(let i=0;i<=n;i++)for(let j=0;j<=m;j++){let r=0
if(!i)r=j?0:1
else if(g[ix[i-1]]&1){let q=1-WF[ix[i-1]]
r=q*FW[(i-1)*w+j]
if(j){let s=i-1-b[j-1]
if(s>=0&&RN[s]>=b[j-1])r+=PP[s]/PP[i-1]*q*FW[s*w+j-1]}}
FW[i*w+j]=r}
DF.fill(0,0,n+2)
for(let j=0;j<m;j++)for(let s=0;s+b[j]<=n;s++){let L=FW[s*w+j]
if(!L||RN[s]<b[j])continue
let e=s+b[j],bw=PP[s]/PP[e]
let Rt=e==n?(j+1==m?1:0):(g[ix[e]]&1?(1-WF[ix[e]])*BW[(e+1)*w+j+1]:0)
if(!Rt)continue
DF[s]+=L*bw*Rt;DF[e]-=L*bw*Rt}
let a=0
for(let i=0;i<n;i++){a+=DF[i];OU[i]=a/T}
return T}
// Loopy belief propagation over the line constraints, warm started across search nodes.
let warm=0,nd=0
const BP=g=>{
if(!warm){MR.fill(.5);MC.fill(.5);warm=1}
for(let it=0;it<IT;it++)for(let ps=0;ps<2;ps++){
let inc=ps?MR:MC,upd=ps?MC:MR
for(let i=0;i<G1;i++)WF[i]=CL(inc[i])
for(let l=ps?H:0;l<(ps?S:H);l++){let ix=IX[l],n=ix.length,u=0
for(let t=0;t<n;t++)if(g[ix[t]]==3){u=1;break}
if(!u)continue
if(!MARG(g,ix,BK[l]))return 0
for(let k=0;k<n;k++){let i=ix[k],p=OU[k],pi=WF[i]
let x=p/pi,y=(1-p)/(1-pi),s=x+y
upd[i]=DMP*(s>0?CL(x/s):.5)+(1-DMP)*upd[i]}}}
for(let i=0;i<G1;i++){let a=CL(MR[i])*CL(MC[i]),b=(1-CL(MR[i]))*(1-CL(MC[i]))
BE[i]=a/(a+b)}
return 1}
const GO=(g,sd)=>{
if(wk>BUD||!PROP(g,sd))return 0
let c=-1
for(let i=0;i<G1;i++)if(g[i]==3){c=i;break}
if(c<0)return g
let bv=2
let fresh=nd++%EVERY?1:BP(g)
if(fresh){let bs=-1
for(let i=0;i<G1;i++){if(g[i]!=3)continue
let p=BE[i],d=p<.5?.5-p:p-.5
if(d>bs)bs=d,c=i,bv=p<.5?1:2}}
let s2=[c/W|0,H+c%W]
for(let k=0;k<2;k++){let v=k?3-bv:bv,h=g.slice()
h[c]=v
let q=GO(h,s2)
if(q)return q
if(wk>BUD)return 0}
return 0}
let r=GO(new Uint8Array(G1).fill(3),[...Array(S).keys()])
return{g:r,used:wk}}
let ids=f.readdirSync(I).sort(),left=TOTAL
for(let k=0;k<ids.length;k++){let id=ids[k]
let L=f.readFileSync(I+'/'+id+'/puzzle.txt','utf8').split('\n'),[W,H]=L[0].split(' ').map(Number)
let nm=s=>s.split(' ').map(Number).filter(x=>x>0),R=[],C=[]
for(let i=0;i<H;i++)R.push(nm(L[1+i]))
for(let i=0;i<W;i++)C.push(nm(L[1+H+i]))
// Share the one wall across the set: unused work rolls over to the puzzles still to come.
let bud=Math.floor(left/(ids.length-k)*1.6)
if(bud>left)bud=left
let o=SOLVE(W,H,R,C,Math.floor(bud/2),.3),g=o.g,used=o.used
if(!g){let o2=SOLVE(W,H,R,C,bud-used,.65);if(o2.g)g=o2.g;used+=o2.used}
left-=used
let s=''
for(let r=0;r<H;r++){for(let c=0;c<W;c++)s+=g&&g[r*W+c]==2?'#':'.'
s+='\n'}
f.mkdirSync(O+'/'+id,{recursive:!0})
f.writeFileSync(O+'/'+id+'/solution.txt',s)}
