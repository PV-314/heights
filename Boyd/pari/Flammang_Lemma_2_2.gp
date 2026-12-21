\\ Generation of p and q in Lemma 2.2. All arithmetic is exact.
\\ Load with \r Flammang_Lemma_2_2.gp
\\ Then call generate_lemma_2_2() for the symbolic pair [p,q].

\\ X denotes a_j*z^j, so X^2 = z^(2*j), and A is the sum of the
\\ terms in f_P whose degrees lie strictly between j and 2*j.

\\ Example for j=3, a_j=-1, A=z^4-z^5:
\\   subst(subst(generate_lemma_2_2(), 'X, -'z^3), 'A, 'z^4-'z^5)

generate_lemma_2_2()={
	my(A,B,b,c,r,u,v,w,X,x,y);

	B=13957/10000;
	b=68/100;
	X='X;
	A='A;

	\\ With common constant c, cancellation of A requires
	\\ c^2 + 2*c*(u-v) = 0. The least value of u^2+v^2 for
	\\ this difference occurs at u=-c/4, v=c/4.
	\\ Take the smallest positive c giving integral u and v.
	c=denominator(1/4);
	u=-c/4;
	v=c/4;

	\\ Choose x, y, r and w independently over the integers in
	\\ p = c + x*X + u*A + r*X^2 and q = c + y*X + v*A + w*X^2.
	\\ Apart from a constant, the upper bound for c^2*a_(2j) is
	\\ (B-1)*x^2 + (B+1)*y^2 - 2*c*x + 2*c*b*abs(c/2+x-y)
	\\     + B*r^2 - 2*c*r + B*w^2 + 2*c*w.
	\\ Replacing abs(h) by h gives a lower bound for this expression.
	\\ The resulting four quadratics have positive leading coefficients.
	\\ Round their real minimisers, then check equality in abs(h) >= h.
	x=round(c*(1-b)/(B-1));
	y=round(c*b/(B+1));
	r=round(c/B);
	w=round(-c/B);
	if(c/2+x-y<0,
		error("The lower bound is not attained");
	);
	return([c+x*X+u*A+r*X^2,c+y*X+v*A+w*X^2]);
}

\\ Independent symbolic checks of the generated pair.
\\ Call check_lemma_2_2(). A return value of 1 denotes success.
check_lemma_2_2()={
	my(A,B,b,D,h,p,pair,q,squared_norm,X);

	pair=generate_lemma_2_2();
	p=pair[1];
	q=pair[2];
	X='X;
	A='A;
	D='D;
	B=13957/10000;
	b=68/100;

	\\ D denotes a_(2j). Terms containing X*A or A^2 have degree
	\\ above 2*j. Check the pure terms through X^2 and the term in A.
	h=p^2*(1+X+A+D*X^2)-q^2;
	if(polcoef(subst(h,X,0),1,A)!=0,
		error("A did not cancel");
	);
	h=subst(h,A,0);
	if(polcoef(h,0,X)!=0 || polcoef(h,1,X)!=32 || polcoef(h,2,X)!=16*(D+5),
		error("Coefficient identity failed");
	);

	\\ squared_norm is the sum of the two squared coefficient norms when
	\\ the sum of squares of the intermediate coefficients is S.
	squared_norm=0;
	for(i=1,2,
		for(k=0,2,
			squared_norm+=polcoef(subst(pair[i],A,0),k,X)^2;
		);
		squared_norm+='S*polcoef(pair[i],1,A)^2;
	);
	if(squared_norm!=60+2*'S,
		error("Squared norm identity failed");
	);
	if(B-1/B>=b,
		error("Bound on G_j failed");
	);
	if(B*subst(squared_norm,'S,2)/16+2*b-5>=2,
		error("Bound on a_(2j) failed");
	);
	return(1);
}
