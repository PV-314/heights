\\ Section 4.  One calculation for each of three ranges of k.
\\ Load in PARI/GP with  \r Flammang_Section_4.gp

\\ Run check_section_4() or check_section_4_row(1).
\\ A = generate_section_4_row(2); verify_section_4_row(2,A)
\\ verify_section_4_row(2,A,1) returns the verified pair [p,q].
\\ No other files are needed.

\\ X = a_j*z^j, Y = a_j*a_k*z^(k-j), Z = a_j*a_k*sgn(D)*z^(N-j-k).
\\                  U       V          X       Y        X^2 Y Z
\\ 1  j<k<2j        Y       X/Y        U V     U        U^3 V^2 Z
\\ 2  2j<k<=3j      Y/X     X^2/Y      U V     U^2 V    U^4 V^3 Z
\\ 3  3j<k          X       Y/X^2      U       U^2 V    U^4 V Z
\\ U and Z have positive degree.  V can be constant only in row 2.
\\ All exponent triples are in U,V,Z.  The 16 monomials are the
\\ products over subsets of the four factors in the last entry below.

check_section_4()={
	my(bounds);

	bounds=vector(3);
	for(row=1,3,
		bounds[row]=check_section_4_row(row);
	);
	print("All three cases verified.");
	return(bounds);
}


check_section_4_row(row)={
	return(verify_section_4_row(row,generate_section_4_row(row)));
}

s4_data(row)={
	my(a,b,c);

	a=[1,0,0];
	b=[0,1,0];
	c=[0,0,1];
	if(type(row)!="t_INT",
		error("Choose a row from 1 to 3");
	);
	if(row==1,
		return([a+b,a,[a,b,2*a+b,c]]);
	);
	if(row==2,
		return([a+b,2*a+b,[a+b,a,2*a+2*b,c]]);
	);
	if(row==3,
		return([a,2*a+b,[a,a+b,2*a,c]]);
	);
	error("Choose a row from 1 to 3");
}

s4_basis(row)={
	my(f,v,w);

	f=s4_data(row)[3];
	v=List();
	forvec(e=[[0,1],[0,1],[0,1],[0,1]],
		w=[0,0,0];
		for(i=1,4,
			w+=e[i]*f[i];
		);
		listput(v,w);
	);
	return(Set(v));
}

\\ A sufficient test for a strictly positive degree, including k=3j.
s4_positive(row,w)={
	if(vecmin(w)<0,
		return(0);
	);
	if(row==2,
		return(w[1]+w[3]>0);
	);
	return(vecmax(w)>0);
}

\\ Impose coefficient 1 at H=X^2 Y Z in p*(1+X-X^2 Y+H)-q*(1-XY-X^2 Y).
\\ All other terms must be H times monomials of strictly positive degree.
s4_equations(row,sums)={
	my(B,f,h,k,keys,left,m,right,rows,shifts,t,w,x,y);

	keys=List();
	m=#sums;
	left=[1,1,-1,1,0];
	right=[-1,0,1,0,1];
	[x,y,f]=s4_data(row);
	t=2*x+y+[0,0,1];
	shifts=[[0,0,0],x,2*x+y,t,x+y];
	for(i=1,m,
		for(j=1,#shifts,
			w=sums[i]+shifts[j];
			if(!s4_positive(row,w-t),
				listput(keys,w);
			);
		);
	);
	keys=Set(keys);
	B=matrix(#keys,2*m);
	h=vector(#keys)~;
	h[setsearch(keys,t)]=1;
	for(i=1,m,
		for(j=1,#shifts,
			k=setsearch(keys,sums[i]+shifts[j]);
			if(k,
				B[k,i]+=left[j];
				B[k,i+m]+=right[j];
			);
		);
	);
	rows=matindexrank(B)[1];
	return([vecextract(B,rows,".."),vecextract(h,rows)]);
}

\\ Group by sums for p,q and by differences for the off-diagonal terms.
s4_prepare(row)={
	my(B,count,D,diffs,freq,h,k,n,S,sums,u,v,W);

	v=s4_basis(row);
	n=#v;
	sums=List();
	diffs=List();
	S=matrix(n,n);
	D=matrix(n,n);
	for(i=1,n,
		for(j=1,i,
			listput(sums,v[i]+v[j]);
			u=v[i]-v[j];
			if(i!=j && !s4_positive(row,u) && !s4_positive(row,-u),
				listput(diffs,u);
			);
		);
	);
	sums=Set(sums);
	diffs=Set(diffs);
	count=vector(#sums);
	freq=vector(#diffs);
	for(i=1,n,
		for(j=1,i,
			k=setsearch(sums,v[i]+v[j]);
			S[i,j]=k;
			if(i==j,
				count[k]++;
			,
				count[k]+=2;
			);
			k=setsearch(diffs,v[i]-v[j]);
			if(k,
				D[i,j]=k;
				freq[k]++;
			);
		);
	);
	[B,h]=s4_equations(row,sums);
	W=B~*(B*matdiagonal(concat(count,count))*B~)^(-1);
	return([S,D,count,freq,B,h,1.*W,71625/100000]);
}

\\ Impose the coefficient conditions and cancel the required mixed terms.
\\ During the search only, also prescribe the trace of the sum.
s4_project_linear(x,data,scale=0)={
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
s4_positive_part(A)={
	my(d,U);

	[d,U]=qfjacobi(A);
	for(i=1,#d,
		if(d[i]<0,
			d[i]=0;
		);
	);
	return(U*matdiagonal(d)*U~);
}

generate_section_4_row(row)={
	my(data,n,scale,steps,x,y,z);

	localprec(18);
	data=s4_prepare(row);
	n=#data[1];
	steps=[1600,350,750][row];
	x=vector(4);
	scale=10^12;
	for(i=1,4,
		x[i]=matrix(n,n);
	);
	print("Generating row ",row,", order ",n);

	\\ Douglas-Rachford iteration, starting with four zero matrices.
	for(iter=1,steps,
		z=s4_project_linear(x,data);
		y=2*z-x;
		for(i=1,4,
			y[i]=s4_positive_part(y[i]);
		);
		x=round(10^15*(x+8/5*(y-z)))/10^15;
	);

	\\ Round to multiples of four, then restore the equations exactly.
	\\ Adding the same diagonal to all four matrices leaves p and q unchanged.
	y=s4_project_linear(4*round(scale*z/4),data,scale);

	for(i=1,4,
		y[i]+=10^6*matid(n);
	);
	return(y);
}

\\ Exact verification independent of the search and its linear equations.
\\ For any polynomial in U,V,Z, check that it has no constant term
\\ after substitution. In row 2 this also excludes pure powers of V.
s4_zero_constant(row,F,U,V,Z)={
	my(g);

	g=subst(subst(F,U,0),Z,0);
	if(row!=2,
		g=subst(g,V,0);
	);
	if(g!=0,
		error("A term of degree zero remains");
	);
}

verify_section_4_row(row,matrices,give_pair=0)={
	my(A,B,bound,C,E,f,H,keys,meanpoly,n,p,power,q,R,
		scale,T,term,terms,U,V,v,vars,X,Y,Z);

	U='U;
	V='V;
	Z='Z;
	v=vector(16);
	n=0;
	scale=10^12;
	meanpoly=0;
	vars=[U,V,Z];

	if(type(row)!="t_INT" || row<1 || row>3,
		error("Choose a row from 1 to 3");
	);
	if(row==1,
		X=U*V;
		Y=U;
		f=[U,V,U^2*V,Z];
	);
	if(row==2,
		X=U*V;
		Y=U^2*V;
		f=[U*V,U,U^2*V^2,Z];
	);
	if(row==3,
		X=U;
		Y=U^2*V;
		f=[U,U*V,U^2,Z];
	);
	H=X^2*Y*Z;

	\\ Use the same lexicographic order as the generator.
	keys=vector(16);
	forvec(e=[[0,1],[0,1],[0,1],[0,1]],
		term=1;
		for(i=1,4,
			term*=f[i]^e[i];
		);
		n++;
		keys[n]=[poldegree(term,U),poldegree(term,V),poldegree(term,Z)];
	);
	keys=Set(keys);
	if(#keys!=16,
		error("Basis size");
	);
	for(i=1,n,
		v[i]=U^keys[i][1]*V^keys[i][2]*Z^keys[i][3];
		if(i>1,
			s4_zero_constant(row,v[i],U,V,Z);
		);
	);
	if(v[1]!=1 || v[n]!=H,
		error("Basis endpoints");
	);

	if(type(matrices)!="t_VEC" || #matrices!=4,
		error("Need four matrices");
	);

	for(i=1,4,
		A=matrices[i];
		if(type(A)!="t_MAT" || matsize(A)!=[n,n] || A!=A~,
			error("Shape or symmetry");
		);
		for(j=1,n,
			for(k=1,j,
				if(type(A[j,k])!="t_INT",
					error("Noninteger entry");
				);
			);
		);
		if(qfsign(A)!=[n,0],
			error("Positive definiteness");
		);
	);

	[A,B,C,E]=matrices;
	p=v*(A-B)*v~;
	q=v*(C-E)*v~;
	if(A[1,1]<=B[1,1],
		error("Sign of p(0)");
	);
	R=p*(1+X-X^2*Y+H)-q*(1-X*Y-X^2*Y);
	for(i=1,3,
		power=poldegree(H,vars[i]);
		for(j=0,power-1,
			if(polcoef(R,j,vars[i])!=0,
				error("Divisibility by H");
			);
		);
	);
	s4_zero_constant(row,R/H-scale,U,V,Z);

	\\ Multiply the off-diagonal terms by H to clear negative powers.
	\\ Extract those divisible by H and check both halves separately.
	T=A+B+C+E;
	for(i=1,n,
		for(j=1,n,
			if(i!=j,
				meanpoly+=T[i,j]*(H/v[i])*v[j];
			);
		);
	);
	terms=meanpoly;
	for(i=1,3,
		power=poldegree(H,vars[i]);
		for(j=0,power-1,
			terms-=polcoef(terms,j,vars[i])*vars[i]^j;
		);
	);
	s4_zero_constant(row,terms/H,U,V,Z);
	for(i=1,3,
		if(poldegree(meanpoly-terms,vars[i])>poldegree(H,vars[i]),
			error("Mixed off-diagonal term");
		);
	);

	\\ Invert the variables in the second half. By symmetry the
	\\ resulting polynomial must be precisely the first half.
	term=meanpoly-terms;
	for(i=1,3,
		term=subst(term,vars[i],1/vars[i]);
	);
	if(H^2*term!=terms,
		error("Off-diagonal symmetry");
	);
	bound=trace(T)/scale;
	if(bound>7164/10000 || bound>=10000/13957,
		error("Insufficient bound");
	);
	print("Row ",row,", p(0) = ",A[1,1]-B[1,1],", bound = ",
		strprintf("0.%012d",trace(T)));
	if(give_pair,
		return([p,q]);
	);
	return(bound);
}
