\\ Generate and check Table 3.1 from scratch in PARI/GP.

\\ Load with \r Flammang_Table1_generate.gp
\\ Run do_row7_work(), for example, or check_all_rows().
\\ For the matrices themselves use data = generate_row(7), then verify_row(7,data).
\\ To obtain [p,q] for that row, use verify_row(7,data,1).
\\ No external files are needed. A stack of 256 MB is ample.

\\ The entries of t are the exponents of H. The list e gives the terms
\\ of E in pE-q. Listing t twice in row 8 gives the coefficient 2.
\\ In every row v consists of all monomial divisors of H.
\\ The third entry of row_data is kept for the matrix export and equals t.

check_row(row)={
	return(verify_row(row,generate_row(row)));
}

check_all_rows()={
	my(bounds);

	bounds=vector(8);
	for(i=1,8,
		bounds[i]=check_row(i);
	);
	return(bounds);
}

do_row1_work()={
	return(check_row(1));
}

do_row2_work()={
	return(check_row(2));
}

do_row3_work()={
	return(check_row(3));
}

do_row4_work()={
	return(check_row(4));
}

do_row5_work()={
	return(check_row(5));
}

do_row6_work()={
	return(check_row(6));
}

do_row7_work()={
	return(check_row(7));
}

do_row8_work()={
	return(check_row(8));
}

row_data(row)={
	my(e,limit,special,steps,t);

	special=[1,-1,0];
	if(type(row)!="t_INT" || row<1 || row>8,
		error("Choose a row from 1 to 8");
	);
	limit=[716000,715594,716399,714518,715593,715330,716150,703112];
	steps=[250,100,1100,800,200,125,100,75];
	if(row==1,
		t=[2,2,1];
		e=[[1,1,1],[2,1,1],t];
	);
	if(row==2,
		t=[4,2,1];
		e=[[2,1,1],[3,1,1],[4,1,1],t];
	);
	if(row==3,
		t=[3,2,1];
		e=[[1,1,0],[2,2,1],t];
	);
	if(row==4,
		t=[3,2,2];
		e=[[1,1,1],[2,2,1],t];
	);

	if(row==5,
		t=[4,3,0];
		e=[[2,1,0],[3,2,0],t];
	);
	if(row==6,
		t=[4,2,0];
		e=[[2,1,0],[3,1,0],[4,1,0],t];
	);
	if(row==7,
		t=[2,1,0];
		e=[[1,0,0],[1,1,0]];
	);
	if(row==8,
		t=[2,1,0];
		e=[[1,0,0],[1,1,0],t,t];
	);
	if(row==2 || row==3,
		special=[0,0,0];
	);
	if(row==4,
		special=[0,1,-1];
	);
	return([t,concat([[0,0,0]],e),t,limit[row],steps[row],special]);
}

box(top)={
	my(v);

	v=List();
	forvec(a=[[0,top[1]],[0,top[2]],[0,top[3]]],
		listput(v,a);
	);
	return(Vec(v));
}

\\ Form the linear equations B*[coefficients of p, coefficients of q]~ = h.
\\ Only the term H and terms not divisible by H need to be specified.
equations(sums,e,t)={
	my(B,h,k,keys,m,rows,u);

	keys=List();
	m=#sums;
	for(i=1,m,
		for(j=1,#e,
			u=sums[i]+e[j];
			if(u==t || vecmin(u-t)<0,
				listput(keys,u);
			);
		);
	);
	keys=Set(keys);
	B=matrix(#keys,2*m);
	h=vector(#keys)~;
	h[setsearch(keys,t)]=1;
	for(i=1,m,
		for(j=1,#e,
			k=setsearch(keys,sums[i]+e[j]);
			if(k,
				B[k,i]++;
			);
		);
		k=setsearch(keys,sums[i]);
		if(k,
			B[k,i+m]=-1;
		);
	);
	rows=matindexrank(B)[1];
	return([vecextract(B,rows,".."),vecextract(h,rows)]);
}

\\ S and D group pairs of monomials by sum and difference of exponents.
\\ For differences we need just the mixed powers, excluding the special quotient.
prepare(row)={
	my(B,count,D,diffs,e,freq,h,k,limit,n,S,special,steps,sums,t,top,u,v,W);

	[t,e,top,limit,steps,special]=row_data(row);
	v=box(top);
	n=#v;
	sums=box(2*top);
	diffs=List();
	S=matrix(n,n);
	D=matrix(n,n);
	count=vector(#sums);
	for(i=1,n,
		for(j=1,i,
			k=setsearch(sums,v[i]+v[j]);
			S[i,j]=k;
			if(i==j,
				count[k]++;
			,
				count[k]+=2;
			);
			u=v[i]-v[j];
			if(vecmin(u)<0 && u!=vecmax(u)*special,
				listput(diffs,u);
			);
		);
	);
	diffs=Set(diffs);
	freq=vector(#diffs);
	for(i=2,n,
		for(j=1,i-1,
			k=setsearch(diffs,v[i]-v[j]);
			if(k,
				D[i,j]=k;
				freq[k]++;
			);
		);
	);
	[B,h]=equations(sums,e,t);

	\\ A coefficient is a sum of count[k] entries. The matrix W gives
	\\ the least-squares correction per entry for each coefficient.
	W=B~*(B*matdiagonal(concat(count,count))*B~)^(-1);
	return([S,D,count,freq,B,h,1.*W,(limit-50)/10^6]);
}

\\ Impose the coefficient conditions and cancel the required mixed terms.
\\ During the search only, also prescribe the trace of the sum.
project_linear(x,data,scale=0)={
	my(B,c,cap,count,D,d,f,freq,g,h,k,m,n,P,Q,r,S,T,W);

	[S,D,count,freq,B,h,W,cap]=data;
	n=#S;
	m=#count;
	P=x[1]-x[2];
	Q=x[3]-x[4];
	T=x[1];
	for(i=2,#x,
		T+=x[i];
	);
	c=vector(2*m)~;
	g=vector(#freq);
	for(i=1,n,
		for(j=1,i,
			k=S[i,j];
			if(i==j,
				f=1;
			,
				f=2;
			);
			c[k]+=f*P[i,j];
			c[m+k]+=f*Q[i,j];
			if(D[i,j],
				g[D[i,j]]+=T[i,j];
			);
		);
	);

	if(scale,
		\\ After rounding, solve the same equations over the rationals.
		r=matinverseimage(B,B*c-scale*h);
		if(#r!=2*m,
			error("Inconsistent coefficient equations");
		);
		d=0;
	,
		r=W*(B*c-h);
		d=(trace(T)-cap)/(4*n);
	);

	for(k=1,#g,
		if(scale,
			g[k]/=4;
		,
			g[k]/=(4*freq[k]);
		);
	);

	T=matrix(n,n);
	for(i=1,n,
		T[i,i]=d;
		for(j=1,i,
			k=S[i,j];
			if(scale && i!=j,
				f=4;
			,
				f=2;
			);
			P[i,j]=r[k]/f;
			P[j,i]=P[i,j];
			Q[i,j]=r[m+k]/f;
			Q[j,i]=Q[i,j];
			if(D[i,j],
				T[i,j]=g[D[i,j]];
				T[j,i]=T[i,j];
			);

			\\ In the exact step put the entire correction in the first
			\\ available pair of entries, keeping both matrices symmetric.
			if(scale,
				r[k]=0;
				r[m+k]=0;
				if(D[i,j],
					g[D[i,j]]=0;
				);
			);
		);
	);
	return(x-[T+P,T-P,T+Q,T-Q]);
}

\\ Replace negative eigenvalues by zero.
positive_part(A)={
	my(d,U);

	[d,U]=qfjacobi(A);
	for(i=1,#d,
		if(d[i]<0,
			d[i]=0;
		);
	);
	return(U*matdiagonal(d)*U~);
}

generate_row(row)={
	my(data,n,scale,steps,x,y,z);

	localprec(18);
	data=prepare(row);
	n=#data[1];
	steps=row_data(row)[5];
	x=vector(4);
	scale=10^10;
	for(i=1,4,
		x[i]=matrix(n,n);
	);
	print("Generating row ",row,", order ",n);

	\\ One restart of the Douglas-Rachford iteration shortens the search.
	for(iter=1,steps+90,
		z=project_linear(x,data);
		y=2*z-x;
		for(i=1,4,
			y[i]=positive_part(y[i]);
		);
		if(iter==steps,
			x=y;
		,
			x+=8/5*(y-z);
		);
		x=round(10^15*x)/10^15;
		if(iter%100==0,
			print("  iteration ",iter," of ",steps+90);
		);
	);

	\\ Multiples of four allow division between two matrices and
	\\ two symmetric entries. Adding the same diagonal preserves p and q.
	y=project_linear(4*round(scale*y/4),data,scale);

	for(i=1,4,
		y[i]+=10^3*matid(n);
	);
	return([y,scale]);
}

\\ The verification routine verify_row uses exact arithmetic.
monomial(a)={
	return('X^a[1]*'Y^a[2]*'Z^a[3]);
}

verify_row(row,data,give_pair=0)={
	my(A,B,bound,C,constant,D,delta,E,e,exponents,extra,limit,
		matrices,mixed,n,p,pairs,power,q,scale,sign_at_equality,
		special,steps,t,target,top,total,v,vars,weight);

	E=0;
	vars=['X,'Y,'Z];

	\\ Store the total weight for each exponent difference in a GP map.
	mixed=Map();
	extra=0;

	[t,e,top,limit,steps,special]=row_data(row);

	[matrices,scale]=data;
	if(type(matrices)!="t_VEC" || #matrices!=4,
		error("Need four matrices");
	);
	if(type(scale)!="t_INT" || scale!=10^10,
		error("Scale");
	);
	exponents=box(top);
	n=#exponents;
	v=vector(n);
	for(i=1,n,
		v[i]=monomial(exponents[i]);
	);
	for(i=1,#e,
		E+=monomial(e[i]);
	);

	for(i=1,4,
		A=matrices[i];
		if(type(A)!="t_MAT" || matsize(A)!=[n,n],
			error("Matrix shape");
		);
		for(j=1,n,
			for(k=1,n,
				if(type(A[j,k])!="t_INT",
					error("Noninteger entry");
				);
			);
		);
		if(A!=A~,
			error("Matrix symmetry");
		);
		if(qfsign(A)!=[n,0],
			error("Positive definiteness");
		);
	);

	[A,B,C,D]=matrices;
	p=v*(A-B)*v~;
	q=v*(C-D)*v~;

	\\ Check divisibility by H and its coefficient in pE-q.
	target=p*E-q;
	constant=target;
	for(i=1,3,
		power=t[i];
		for(j=0,power-1,
			if(polcoef(target,j,vars[i])!=0,
				error("Divisibility");
			);
		);
		constant=polcoef(constant,power,vars[i]);
	);
	if(constant!=scale,
		error("Target coefficient");
	);
	constant=A[1,1]-B[1,1];
	if(row==7 && constant>0,
		error("Sign of p(0)");
	);
	if((row==2 || row==3 || row==6 || row==8) && constant<0,
		error("Sign of p(0)");
	);

	\\ Collect the mixed powers in the lower triangle. The other half
	\\ gives the conjugates. Nonconstant unmixed powers have mean zero.
	total=A+B+C+D;
	for(i=2,n,
		for(j=1,i-1,
			delta=exponents[i]-exponents[j];
			if(vecmin(delta)>=0,
				next;
			);
			if(!mapisdefined(mixed,delta,&weight),
				weight=0;
			);
			mapput(mixed,delta,weight+total[i,j]);
		);
	);

	if(row==5,
		sign_at_equality=1;
	,
		sign_at_equality=-1;
	);
	pairs=Mat(mixed);
	for(i=1,matsize(pairs)[1],
		weight=pairs[i,2];
		if(weight==0,
			next;
		);
		delta=pairs[i,1];
		if(delta!=vecmax(delta)*special,
			error("Mixed term");
		);

		\\ Equal exponents are excluded in rows 7 and 8.
		if(row<=6,
			extra+=weight*sign_at_equality^vecmax(delta);
		);
	);

	if(extra>0,
		error("Positive contribution to the mean");
	);
	bound=trace(total)/scale;
	if(bound>limit/10^6 || bound>=10000/13957,
		error("Insufficient bound");
	);
	print("Row ",row,", order ",n,", p(0) = ",constant,", bound = ",
		strprintf("0.%010d",trace(total)));
	if(give_pair,
		return([p,q]);
	);
	return(bound);
}

\\ Keep this last. Changing the stack size can interrupt read().
{
	if(default(parisize)<256000000,
		default(parisize,256000000);
	);
}
