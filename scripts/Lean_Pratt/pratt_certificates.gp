default(parisizemax,4*10^9);
certs=List(); seen=Map();
pratt(p)={my(f,a); if(p<10^6 || mapisdefined(seen,p), return); mapput(seen,p,1); f=factor(p-1); a=2; while(!(Mod(a,p)^(p-1)==1 && prod(i=1,#f~, Mod(a,p)^((p-1)/f[i,1])!=1)), a++); for(i=1,#f~, pratt(f[i,1])); listput(certs,[p,a,f]);}
PP(k)=([2,1;1,0]^k)[2,1];
foreach([27,31,39,83,139],k, pratt(PP(k)^2-2));
for(i=1,#certs, my(c=certs[i]); print(c[1]," ",c[2]," ",Vec(c[3][,1])," ",Vec(c[3][,2])));
quit();
