\\ Subsection 3.2, Lemma 3.3. All arithmetic is exact.

\\ In GP:  \r Flammang_Lemma_3_3.gp
\\         [p,q,G,v,w] = do_lemma_3_3_vector_work(1);
\\         [p,q,G,v,w] = do_lemma_3_3_vector_work(-1);
\\ G is the minimising column [G_0,G_g,...,G_(5g)]~ with G_0 = 1.
\\ The coefficients of p and q are stored as rows in increasing degree.

\\ Start with p = q = 1. Keep q(0) = 1 and vary one coefficient
\\ at a time. Halve the step when a full pass gives no improvement.
generate_lemma_3_3_vectors(aj)={
	my(best,c,h,improved,trial,value);

	c=[1,0,0,0,0,0,1,0,0,0,0,0];
	if(aj!=1 && aj!=-1,
		error("a_j must be 1 or -1");
	);
	best=s33_quotient(c,aj);
	for(k=1,6,
		h=1/2^k;
		improved=1;
		while(improved,
			improved=0;
			for(i=1,12,
				if(i==7,
					next;
				);
				forstep(d=-1,1,2,
					trial=c;
					trial[i]+=d*h;
					value=s33_quotient(trial,aj);
					if(value>best,
						c=trial;
						best=value;
						improved=1;
					);
				);
			);
		);
	);

	\\ Scale and round, retaining the first pair for which the
	\\ integer part of the minimum suffices for the contradiction.
	for(m=1,64,
		trial=round(m*c);
		value=s33_quotient(trial,aj)*norml2(trial);
		if(floor(value)>norml2(trial)*(13957/10000)^2,
			return([trial[1..6],trial[7..12]]);
		);
	);
	error("No suitable pair found");
}

do_lemma_3_3_vector_work(aj)={
	my(A,B,C,G,p,q,r,t,v,w);

	[p,q]=generate_lemma_3_3_vectors(aj);
	A=s33_matrix(p)*s33_matrix([1,0,0,aj,-1,aj]);
	B=s33_matrix(q);
	G=s33_minimiser(A~*A+B~*B);

	\\ Scale the two transposed products at the minimum by 8.7.
	v=(87/10)*(A*G)~;
	w=(87/10)*(B*G)~;

	\\ Cancel G_(5g),...,G_g in that order. At step i we need
	\\ 5*x + 9*y = r. All integer solutions are (2*r+9*t,-r-5*t).
	\\ Minimise the squared distance to (v[i],w[i]) by rounding
	\\ the real minimiser in t. Here 106 = 9^2 + 5^2.
	forstep(i=6,2,-1,
		r=0;
		for(j=i+1,6,
			r-=v[j]*A[j,i]+w[j]*B[j,i];
		);
		t=round((9*(v[i]-2*r)-5*(w[i]+r))/106);
		v[i]=2*r+9*t;
		w[i]=-r-5*t;
	);
	v[1]=round(v[1]);
	w[1]=round(w[1]);

	\\ Check the cancellation and the Cauchy-Schwarz bound.
	C=v*A+w*B;
	if(C[2..6]!=vector(5),
		error("Cancellation failed");
	);
	if(C[1]^2<=(norml2(v)+norml2(w))*norml2(concat(p,q))*(13957/10000)^2,
		error("Insufficient lower bound");
	);

	print("a_j = ",aj);
	print("p = ",p);
	print("q = ",q);
	print("G = ",G);
	print("v = ",v);
	print("w = ",w);
	return([p,q,G,v,w]);
}

\\ Check a proposed minimum without solving for the minimiser.
\\ G may be a row or column of five entries G_g,...,G_(5g),
\\ optionally preceded by G_0 = 1. Use exact integers or fractions.
\\ For example, with a_j = 1, enter the five values directly:
\\ G = [1665307726,-959560211,-2606203978,1593716594,-2313934793]/5318212066;
\\ check_lemma_3_3_minimum(G)
\\ For either sign aj, the defaults for p and q are those of Lemma 3.3.
\\ check_lemma_3_3_minimum(G, aj)
\\ check_lemma_3_3_minimum(G, aj, p, q)
\\ Return 1 if all five partial derivatives vanish and 0 otherwise.
check_lemma_3_3_minimum(G,{aj=1},{p=[5,-2*aj,5,3*aj,0,3*aj]},{q=[9,0,-3,-4*aj,1,-2*aj]})={
	my(A,B,c,derivatives);

	if(type(aj)!="t_INT" || (aj!=1 && aj!=-1),
		error("a_j must be 1 or -1");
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
	if(#G==5,
		G=concat([1],Vec(G));
	);
	if(#G!=6 || G[1]!=1,
		error("Supply five entries or six starting with G_0 = 1");
	);
	if(#p!=6 || #q!=6,
		error("p and q must each have six entries");
	);
	if(norml2(p)+norml2(q)==0,
		error("p and q cannot both be zero");
	);

	G=Col(G);
	A=s33_matrix(p)*s33_matrix([1,0,0,aj,-1,aj]);
	B=s33_matrix(q);

	\\ Differentiate the numerator ||A*G||^2 + ||B*G||^2.
	\\ G_0 is fixed, so omit the first derivative.
	derivatives=2*(A~*(A*G)+B~*(B*G));
	derivatives=Vec(derivatives[2..6]);
	print("Partial derivatives in order G_g, ..., G_(5g) = ",derivatives);

	\\ The numerator is convex, being a sum of squares of affine functions.
	if(derivatives==vector(5),
		print("The supplied values give a minimum.");
		return(1);
	);
	print("The supplied values do not give a minimum.");
	return(0);
}

\\ Multiplication restricted to the degrees 0,g,...,5g.
s33_matrix(c)={
	my(A);

	A=matrix(6,6);
	for(i=1,6,
		for(j=1,i,
			A[i,j]=c[i-j+1];
		);
	);
	return(A);
}

\\ The numerator is G~ * H * G. The last five entries of H * G
\\ vanish at the minimum. The first entry of G is fixed at 1.
s33_minimiser(H)={
	my(t);

	t=matsolve(H[2..6,2..6],-H[2..6,1]);
	return(concat([1]~,t));
}

\\ The first six entries of c give p, the last six give q.
\\ A * G and B * G give the retained coefficients of pF and qG.
\\ Since q has nonzero constant term, B is invertible.
s33_quotient(c,aj)={
	my(A,B,G,H);

	A=s33_matrix(c[1..6])*s33_matrix([1,0,0,aj,-1,aj]);
	B=s33_matrix(c[7..12]);
	H=A~*A+B~*B;
	G=s33_minimiser(H);
	return((G~*H*G)/norml2(c));
}