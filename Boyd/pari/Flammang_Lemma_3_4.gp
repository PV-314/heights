\\ Subsection 3.2, Lemma 3.4. All arithmetic is exact.

\\ In GP:  \r Flammang_Lemma_3_4.gp
\\         [p,q,G,u,v,w] = do_lemma_3_4_vector_work(1);
\\         [p,q,G,u,v,w] = do_lemma_3_4_vector_work(-1);
\\ G is the minimising column [G_0,G_g,...,G_(7g)]~ with G_0 = 1.
\\ The coefficients of p and q are stored as rows in increasing degree.

do_lemma_3_4_vector_work(e)={
	my(A,B,C,coefficients,G,H,m,p,q,r,triple,u,v,w,weight);

	[p,q,m]=generate_lemma_3_4_vectors(e);
	if(m!=3 || p[1]!=2 || q[1]!=5,
		error("Unexpected leading entries or scale");
	);

	\\ A*G, B*G and C*G represent F_I*p, G_I*q and 3*G_I*v_G.
	A=s34_matrix(p)*s34_matrix([1,0,0,-e,0,e,0,-e]);
	B=s34_matrix(q);
	C=m*s34_matrix([1,e,1,0,-1,-e,-1,-e]);
	H=A~*A+B~*B+C~*C;

	\\ The last seven entries of H*G vanish at the minimum.
	G=concat([1]~,matsolve(H[2..8,2..8],-H[2..8,1]));
	u=16*(A*G)~;
	v=16*(B*G)~;
	w=16*(C*G)~;

	\\ Cancel G_(7g),...,G_g in that order. The three matrices
	\\ are lower triangular with diagonal entries 2, 5 and 3.
	\\ The first entries of u,v,w are already integers.
	forstep(i=8,2,-1,
		r=0;
		for(j=i+1,8,
			r-=u[j]*A[j,i]+v[j]*B[j,i]+w[j]*C[j,i];
		);
		triple=s34_round(u[i],v[i],w[i],r);
		u[i]=triple[1];
		v[i]=triple[2];
		w[i]=triple[3];
	);

	\\ Check the identity for arbitrary G and the final inequalities.
	coefficients=u*A+v*B+w*C;
	if(coefficients!=[8638,0,0,0,0,0,0,0],
		error("Coefficient identity failed");
	);
	weight=norml2(u)+norml2(v)+norml2(w);
	if(weight!=137854 || norml2(p)+norml2(q)!=216,
		error("Incorrect squared norms");
	);
	if(coefficients[1]^2/weight<=2165/4,
		error("Insufficient lower bound");
	);
	if((2165/4+9/4)/279!=1087/558 || 1087/558<=(13957/10000)^2,
		error("Final comparison failed");
	);

	print("p = ",p);
	print("q = ",q);
	print("G = ",G);
	print("u = ",u);
	print("v = ",v);
	print("w = ",w);
	return([p,q,G,u,v,w]);
}

\\ Check a proposed minimum without solving for the minimiser.
\\ G may be a row or column of seven entries G_g,...,G_(7g),
\\ optionally preceded by G_0 = 1. Use exact integers or fractions.
\\ Here e denotes eta. For either sign, p and q default to those of Lemma 3.4.
\\ Example for eta = 1:
\\ G = [813848083655,4981141328055,8273456812849,-4649875465709,-4562711196860,146942965937,4452730400411]/16863484977338;
\\ check_lemma_3_4_minimum(G)
\\ Other calls:
\\ check_lemma_3_4_minimum(G, e)
\\ check_lemma_3_4_minimum(G, e, p, q)
\\ Return 1 if all seven partial derivatives vanish and 0 otherwise.
check_lemma_3_4_minimum(G,{e=1},{p=[2,3*e,-4,-4*e,6,-e,5,-5*e]},{q=[5,3*e,-3,2*e,4,-e,2,4*e]})={
	my(A,B,C,c,derivatives);

	if(type(e)!="t_INT" || (e!=1 && e!=-1),
		error("eta must be 1 or -1");
	);
	for(k=1,3,
		c=[G,p,q][k];
		if(type(c)!="t_VEC" && type(c)!="t_COL",
			error("G, p and q must be rows or columns");
		);
		for(i=1,#c,
			if(type(c[i])!="t_INT" && type(c[i])!="t_FRAC",
				error("Use exact integers or fractions for G, p and q");
			);
		);
	);
	if(#G==7,
		G=concat([1],Vec(G));
	);
	if(#G!=8 || G[1]!=1,
		error("Supply seven entries or eight starting with G_0 = 1");
	);
	if(#p!=8 || #q!=8,
		error("p and q must each have eight entries");
	);
	if(norml2(p)+norml2(q)==0,
		error("p and q cannot both be zero");
	);

	G=Col(G);
	A=s34_matrix(p)*s34_matrix([1,0,0,-e,0,e,0,-e]);
	B=s34_matrix(q);
	C=s34_matrix([1,e,1,0,-1,-e,-1,-e]);

	\\ Differentiate ||A*G||^2 + ||B*G||^2 + 9*||C*G||^2.
	\\ G_0 is fixed, so omit the first derivative.
	derivatives=2*(A~*(A*G)+B~*(B*G)+9*C~*(C*G));
	derivatives=Vec(derivatives[2..8]);
	print("Partial derivatives in order G_g, ..., G_(7g) = ",derivatives);

	\\ C is lower triangular with diagonal entries 1. The sum is
	\\ strictly convex, so a stationary point is the unique minimiser.
	if(derivatives==vector(7),
		print("The supplied values give the unique minimum.");
		return(1);
	);
	print("The supplied values do not give a minimum.");
	return(0);
}

\\ Multiplication restricted to the degrees 0,g,...,7g.
s34_matrix(v)={
	my(A,n);

	n=#v;
	A=matrix(n,n);
	for(i=1,n,
		for(j=1,i,
			A[i,j]=v[i-j+1];
		);
	);
	return(A);
}

\\ Lemma 3.4.  Here e denotes eta.  The first eight entries of v are
\\ the coefficients of p, the last eight those of q.  R maps G to F
\\ at the retained degrees and D is the matrix of ||G_I v_G||^2.
\\
\\ Add m^2 times the extra Parseval inequality to the one for pF, qG.
\\ If L is the minimum of the resulting quadratic form with G_0 = 1,
\\ then L + m^2/4 <= (||p||^2 + ||q||^2 + 7*m^2) M(P)^2.
\\ Multiplying v and m by a common factor leaves this bound unchanged.

s34_bound(v,m,R,D)={
	my(A,B,H,minimum,order);

	A=s34_matrix(v[1..8])*R;
	B=s34_matrix(v[9..16]);
	H=A~*A+B~*B+m^2*D;
	order=[2,3,4,5,6,7,8,1];

	\\ H is positive definite since m > 0 and D is positive definite.
	\\ Put G_0 last and complete the squares in G_g, ..., G_(7g).
	\\ The last diagonal entry is the minimum when G_0 = 1.
	minimum=qfgaussred(vecextract(H,order,order))[8,8];
	return((minimum+m^2/4)/(norml2(v)+7*m^2));
}

generate_lemma_3_4_vectors(e)={
	my(best,C,change,D,improved,m,old,passes,R,trial,v,value);

	if(type(e)!="t_INT" || (e!=1 && e!=-1),
		error("eta must be 1 or -1");
	);
	print("Searching for the vectors of Lemma 3.4 for eta = ",e);
	R=s34_matrix([1,0,0,-e,0,e,0,-e]);
	C=s34_matrix([1,e,1,0,-1,-e,-1,-e]);
	D=C~*C;

	\\ Work with integer entries for v, so that v/m gives the two
	\\ coefficient vectors before rounding.  Start with -eta*z^(7g) and 1.
	m=2;
	v=vector(16);
	v[8]=-e*m;
	v[9]=m;
	best=s34_bound(v,m,R,D);

	\\ Try steps of 1/4, 1/8, ..., 1/2^18 in each coefficient.
	\\ Doubling both v and m halves the step without changing the bound.
	for(k=2,18,
		v=2*v;
		m=2*m;
		improved=1;
		passes=0;
		while(improved,
			improved=0;
			if(passes%8==0,
				old=v;
			);
			passes++;
			for(i=1,16,
				forstep(d=-1,1,2,
					trial=v;
					trial[i]+=d;
					value=s34_bound(trial,m,R,D);
					if(value>best,
						v=trial;
						best=value;
						improved=1;
					);
				);
			);

			\\ After every eight passes, try repeating the combined change
			\\ if the last pass improved the bound.
			\\ Double this change while it continues to improve the bound.
			if(passes%8==0 && improved,
				change=v-old;
				value=s34_bound(v+change,m,R,D);
				while(value>best,
					v+=change;
					best=value;
					change*=2;
					value=s34_bound(v+change,m,R,D);
				);
			);
		);
	);

	\\ Try integer scales in increasing order.  At scale j the extra
	\\ inequality has multiplier j^2.  Check the bound AFTER rounding.
	for(j=1,64,
		trial=round(j*v/m);
		if(s34_bound(trial,j,R,D)>(13957/10000)^2,
			print("Lemma 3.4, eta = ",e,", scale = ",j,", multiplier = ",j^2);
			return([trial[1..8],trial[9..16],j]);
		);
	);
	error("No suitable pair found for eta = ",e);
}

\\ Find the nearest integer triple satisfying 2*x + 5*y + 3*z = r.
\\ A triple at distance less than 2 must have |y-b| and |z-c| less
\\ than 2. The equation determines x. Check that such a triple exists.
s34_round(a,b,c,r)={
	my(best,distance,triple,x);

	best=4;
	for(y=ceil(b-2),floor(b+2),
		for(z=ceil(c-2),floor(c+2),
			x=(r-5*y-3*z)/2;
			if(denominator(x)!=1,
				next;
			);
			distance=(x-a)^2+(y-b)^2+(z-c)^2;
			if(distance<best,
				best=distance;
				triple=[x,y,z];
			);
		);
	);
	if(best==4,
		error("No admissible triple at distance less than 2");
	);
	return(triple);
}
