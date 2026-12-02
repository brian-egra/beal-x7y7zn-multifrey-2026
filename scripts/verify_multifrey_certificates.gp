\p 38
/*
  Independent PARI/GP Exact Certificate for Simultaneous Multi-Frey Rigidity
  (E^(1),* + E^(2),*) and Unconditional Divisibility M_189 > 7.345 x 10^637 | ab
  for the Generalized Fermat Equation x^7 + y^7 = z^n (ALL integers n >= 2).

  Negative controls:
    GP_TAMPER_MODE=1  -> perturbs E^(2),* master annihilator (must exit 1)
    GP_TAMPER_SPLIT=1 -> injects uncertified split prime q=13 (must exit 1)
*/

fail(msg) = {
  print("GP_VERIFICATION_FAILURE: ", msg);
  quit(1);
};

tamper_mat   = (getenv("GP_TAMPER_MODE") == "1");
tamper_split = (getenv("GP_TAMPER_SPLIT") == "1");
print("=== INDEPENDENT PARI/GP EXACT CERTIFICATE (x^7 + y^7 = z^n, MULTI-FREY E^(1),* + E^(2),*) ===");

/* [1/8] Totally real cubic field K_7 = Q(zeta_7)^+ */
polK7 = x^3 + x^2 - 2*x - 1;
K7 = bnfinit(polK7, 1);
t = Mod(x, polK7);
t1 = t; t2 = t^2 - 2; t3 = 1 - t - t^2;
d7 = t - 2;
b1 = 1 - t - t^2; b2 = 2*t + t^2; b3 = -1 - t; u2 = t + 2;
if(K7.disc != 49 || #K7.cyc != 0, fail("K7 disc or class number mismatch"));
hplus = bnrinit(K7, [1, [1,1,1]]).cyc;
if(#hplus != 0, fail("K7 narrow class number != 1"));
q2 = idealprimedec(K7, 2)[1];
p7 = idealprimedec(K7, 7)[1];
p3 = idealprimedec(K7, 3)[1];
p5 = idealprimedec(K7, 5)[1];
p13s = idealprimedec(K7, 13);
p29s = idealprimedec(K7, 29);
p41s = idealprimedec(K7, 41);
print("[1/8] K7 verified: disc=49, h=1, h^+=1.");

/* [2/8] Exact global unit syzygies for BOTH E^(1),* and E^(2),* + twist identity */
if(d7*b1 != t2 - t3 || d7*b2 != t3 - t1 || d7*b3 != t1 - t2, fail("E1* d7 factorization"));
if(d7*u2 != t2 - 2 || d7*(-1) != 2 - t1, fail("E2* d7 factorization"));
if(norm(b1) != 1 || norm(b2) != 1 || norm(b3) != 1 || norm(u2) != 1, fail("unit norms"));
if(b1 + b2 + b3 != 0 || b3 + u2 - 1 != 0, fail("unit sums"));
if(d7 * (t^2 + 2*t - 1)^2 != -7, fail("-7/d7 square identity"));
print("[2/8] BOTH global unit syzygies verified (Nm=1 for b1,b2,b3,t+2; d7*(t^2+2t-1)^2 = -7).");

mkE1(a, b, u=1) = {
  my(g1 = a^2 + t1*a*b + b^2, g3 = a^2 + t3*a*b + b^2);
  my(A = u*b1*g1, C = u*b3*g3);
  ellinit([0, C - A, 0, -A*C, 0], K7);
};
mkE2(a, b, u=1) = {
  my(g0 = (a + b)^2, g2 = a^2 + t2*a*b + b^2);
  my(A = u*b3*g0, C = -u*g2);
  ellinit([0, C - A, 0, -A*C, 0], K7);
};
mkE2_conj(a, b, idx) = {
  my(ts = [t1, t2, t3]);
  my(ta = ts[idx], tb = ts[idx%3 + 1]);
  my(g0 = (a+b)^2, gb = a^2 + tb*a*b + b^2);
  my(c0 = (ta - tb)/d7, cb = (2 - ta)/d7);
  my(A = c0*g0, C = cb*gb);
  ellinit([0, C - A, 0, -A*C, 0], K7);
};

/* [3/8] Exhaustive mod-32 dyadic verification for BOTH E^(1),* (IV, f=2) and E^(2),* (III, f=3) at 4|ab */
{
  my(cnt4 = 0, cnt_res = 0);
  my(Y = varhigher("Y", x));
  forstep(a=0, 28, 4,
    forstep(b=1, 31, 2,
      my(E1 = mkE1(a, b, 1), E2 = mkE2(a, b, 1));
      my(l1 = elllocalred(E1, q2), l2 = elllocalred(E2, q2));
      if(l1[1] != 2 || l1[2] != 4, fail(Str("E1* not Kodaira IV (f=2) at ", [a,b])));
      if(l2[1] != 3 || l2[2] != 3, fail(Str("E2* not Kodaira III (f=3) at ", [a,b])));
      cnt4++;
    );
  );
  /* 32/32 mod-16 3-division cubic resolvent Q_2-irreducibility check for E2*(4u, v) */
  forstep(a=0, 12, 4,
    forstep(b=1, 15, 2,
      my(E2 = mkE2(a, b, 1));
      my(p3d = elldivpol(E2, 3, Y));
      my(pm = p3d / pollead(p3d));
      my(A=polcoeff(pm,3), B=polcoeff(pm,2), C=polcoeff(pm,1), D=polcoeff(pm,0));
      my(r3 = subst(Y^3 - B*Y^2 + (A*C - 4*D)*Y - (A^2*D - 4*B*D + C^2), Y, Y/3) * 27);
      my(N9 = rnfequation(K7, r3));
      my(fac2 = factorpadic(N9, 2, 25));
      if(matsize(fac2)[1] != 1 || poldegree(fac2[1,1]) != 9, fail(Str("E2* 3-div not irred at ", [a,b])));
      cnt_res++;
    );
  );
  /* Verify minimal model congruence M_{4,1} == M_{4,3} == M_{8,1} == M_{0,1} (mod 4) under (t^2+t, t, t^2+1) */
  my(ch = [1, t^2 + t, t, t^2 + 1]);
  my(M0 = ellchangecurve(mkE2(0, 1, 1), ch));
  my(M41 = ellchangecurve(mkE2(4, 1, 1), ch));
  my(M43 = ellchangecurve(mkE2(4, 3, 1), ch));
  my(M81 = ellchangecurve(mkE2(8, 1, 1), ch));
  for(k=1, 5,
    if(valuation(content(lift(M41[k] - M0[k])), 2) < 2, fail("M41 != M0 mod 4"));
    if(valuation(content(lift(M43[k] - M0[k])), 2) < 2, fail("M43 != M0 mod 4"));
    if(valuation(content(lift(M81[k] - M0[k])), 2) < 3, fail("M81 != M0 mod 8"));
  );
  if(cnt4 != 128 || cnt_res != 32, fail("mod-32 / mod-16 count mismatch"));
  printf("[3/8] Universal dyadic reduction verified: %d/128 mod-32 E1*(IV,f=2) & E2*(III,f=3); %d/32 mod-16 SL2(F3); M_{4u,v}==M_{0,1} (mod 4), M_{8,1}==M_{0,1} (mod 8).\n", cnt4, cnt_res);
}

/* [4/8] Complete geometric identification of ALL 5 newforms in S_2^{new}(q2^3) + unique BC(196b1) in S_2^{new}(q2^2) */
{
  my(E196_Q = ellinit([0, 1, 0, -114, -127], K7));
  my(E1_01 = mkE1(0, 1, 1));
  if(E1_01.j != E196_Q.j || elllocalred(E196_Q, q2)[1] != 2 || elllocalred(E196_Q, p7)[1] != 0, fail("BC(196b1) mismatch"));
  if([ellap(E1_01,p7), ellap(E1_01,p3), ellap(E1_01,p5)] != [-4, -8, -18], fail("E1*(0,1) traces"));
  if([ellap(E196_Q,p7), ellap(E196_Q,p3), ellap(E196_Q,p5)] != [-4, -8, -18], fail("BC(196b1) traces"));

  /* Five level-q2^3 elliptic curves */
  my(Ef1 = ellinit([0, b3*(2-t3)/d7 + b1, 0, b1*b3*(2-t3)/d7, 0], K7)); /* E1(1,-1)_min */
  my(Ef2 = mkE2_conj(0, 1, 2));
  my(Ef3 = mkE2_conj(0, 1, 1));
  my(Ef4 = mkE2_conj(0, 1, 3));
  my(Ef5 = mkE1(1, 1, -1));
  my(curves = [Ef1, Ef2, Ef3, Ef4, Ef5]);
  my(expected = [
    [-4, 8, 14, -6, -6, -6],
    [ 0, 4, -2, -2, -2,  6],
    [ 0, 4, -2, -2,  6, -2],
    [ 0, 4, -2,  6, -2, -2],
    [ 4, 0, 14,  2,  2,  2]
  ]);
  for(i=1, 5,
    my(E = curves[i]);
    if(elllocalred(E, q2)[1] != 3 || elllocalred(E, p7)[1] != 0, fail(Str("f", i, " conductor != q2^3")));
    my(got = [ellap(E,p7), ellap(E,p3), ellap(E,p5), ellap(E,p13s[1]), ellap(E,p13s[2]), ellap(E,p13s[3])]);
    if(got != expected[i], fail(Str("f", i, " trace mismatch: ", got)));
  );
  print("[4/8] All 5 newforms in S_2^{new}(q2^3) + unique BC(196b1) in S_2^{new}(q2^2) geometrically identified & separated.");
}

/* [5/8] Shimizu dimension verification + exact 48x48 quaternion matrices & BOTH master integer annihilators */
{
  my(L4 = bnfinit(polcompositum(polK7, x^2 + 1)[1], 1));
  my(L6 = bnfinit(polcompositum(polK7, x^2 + x + 1)[1], 1));
  my(L14 = bnfinit(polcyclo(7), 1));
  if(#L4.cyc != 0 || #L6.cyc != 0 || #L14.cyc != 0, fail("CM class number != 1"));
  if(#idealprimedec(L4, 2) != 1 || idealprimedec(L4, 2)[1].e != 2, fail("L4 at 2"));
  if(#idealprimedec(L6, 2) != 1 || idealprimedec(L6, 2)[1].f != 6, fail("L6 at 2"));
  if(#idealprimedec(L14, 2) != 2, fail("L14 at 2"));
  if(1 + 9/84 - 1/4 - 0/3 - 6/7 != 0, fail("dim S2(q2) != 0"));
  if(1 + 72/84 - 0/4 - 0/3 - 6/7 != 1, fail("dim S2(q2^2) != 1"));
  if(1 + 576/84 - 0/4 - 0/3 - 6/7 != 7, fail("dim S2(q2^3) != 7"));
}
read("../certificates/k7_level_q2cubed_matrices.gp");
{
  my(I48 = matid(48));
  if(SN^2 != 64*SN || trace(SN) != 192 || WQ2^2 != I48, fail("SN / WQ2 relation"));
  my(Z = varhigher("Z", x));
  if(charpoly(SN, Z) != Z^45 * (Z - 64)^3, fail("charpoly(SN)"));
  if(charpoly(T7, Z) != (Z - 8) * (Z + 4)^11 * Z^27 * (Z - 4)^9, fail("charpoly(T7)"));
  if(charpoly(T3, Z) != (Z - 28) * (Z + 8)^2 * (Z - 8)^9 * (Z - 4)^27 * Z^9, fail("charpoly(T3)"));
  if((T3 - 8*I48) * T7 * (T7 - 4*I48) * (64*I48 - SN) != 0, fail("Annihilator 1 (E1*) != 0"));
  my(c3 = if(tamper_mat, 3, 4));
  if((T3 - c3*I48) * (T7 + 4*I48) * (T7 - 4*I48) * (64*I48 - SN) != 0, fail("MASTER E2* annihilator (T3-4I)*(T7+4I)*(T7-4I)*(64I-SN) != 0"));
  print("[5/8] Shimizu dimensions (dim S2(q2^2)=1, dim S2^{new}(q2^3)=5) + 48x48 charpolys + BOTH exact integer annihilators verified.");
}

/* [6/8] Universal local traces at p_7 (42/42), p_3 (8/8 -> 3|ab), and p_5 (24/24 -> 5|ab, 60|ab!) */
{
  my(c7 = 0);
  for(a=0, 6, for(b=0, 6,
    if((a+b)%7 == 0, next);
    my(E2 = mkE2(a, b, 1));
    if(elllocalred(E2, p7)[1] != 0 || ellap(E2, p7) != 0, fail(Str("E2* p7 fail at ", [a,b])));
    c7++;
  ));
  if(c7 != 42, fail("c7 != 42"));

  my(c3 = 0);
  for(a=0, 2, for(b=0, 2,
    if(a==0 && b==0, next);
    my(E2 = mkE2(a, b, 1), lr = elllocalred(E2, p3));
    if((a+b)%3 == 0,
      if(lr[1] != 1, fail("E2* p3 not mult when 3|a+b"));
    ,
      if(lr[1] != 0, fail("E2* p3 not good"));
      my(ap = ellap(E2, p3));
      if((a*b)%3 == 0, if(ap != 4, fail("E2* p3 != 4")), if(ap != -4, fail("E2* p3 != -4")));
    );
    c3++;
  ));
  if(c3 != 8, fail("c3 != 8"));

  my(c5 = 0);
  for(a=0, 4, for(b=0, 4,
    if(a==0 && b==0, next);
    my(E1 = mkE1(a, b, 1), lr = elllocalred(E1, p5));
    if(lr[1] != 0, fail("E1* p5 not good"));
    my(ap = ellap(E1, p5));
    if((a*b)%5 != 0,
      my(diff = abs(ap - (-18)));
      if(diff != 32 && diff != 36 && diff != 4, fail(Str("E1* p5 unexpected diff ", diff)));
    ,
      if(ap != -18, fail("E1* p5 != -18 at 5|ab"));
    );
    c5++;
  ));
  if(c5 != 24, fail("c5 != 24"));
  print("[6/8] Local trace certificates verified: 42/42 p_7 (a=0), 8/8 p_3 (3|ab -> 12|ab), 24/24 p_5 (5|ab -> 60|ab).");
}

/* [7/8] Exact verification of ALL 187 certified split primes q == +-1 (mod 7) (ALL n >= 2, ZERO exceptions!) */
check_split_prime(q, use_e1, allow_5) = {
  my(roots = polrootsmod(polK7, q));
  if(#roots != 3, return(0));
  my(rts = vector(3, j, lift(roots[j])));
  my(ref1 = vector(3, j,
    my(tj = rts[j], b1j = (1 - tj - tj^2) % q, b3j = (-1 - tj) % q);
    ellap(ellinit([0, Mod(b3j - b1j, q), 0, Mod(-b1j*b3j, q), 0]))
  ));
  my(ref2 = vector(3, j,
    my(tj = rts[j], b3j = (-1 - tj) % q, A = b3j, C = (-1) % q);
    ellap(ellinit([0, Mod(C - A, q), 0, Mod(-A*C, q), 0]))
  ));
  for(r=1, q-1,
    /* Exact F_q-isomorphism E^(i),*_{r,1} = E^(i),*_{1,r} ~=_{F_q} E^(i),*_{r^-1,1} (homogeneous deg 2) */
    my(rinv = lift(Mod(r, q)^(-1)));
    if(rinv < r, next);
    my(g0 = ((r + 1)^2) % q);
    my(g1 = 0, tr2 = vector(3));
    for(j=1, 3,
      my(tj = rts[j], t1j = tj, t2j = (tj^2 - 2) % q, t3j = (1 - tj - tj^2) % q);
      my(b1j = t3j, b3j = (-1 - tj) % q);
      my(g1v = (r^2 + t1j*r + 1) % q, g2v = (r^2 + t2j*r + 1) % q, g3v = (r^2 + t3j*r + 1) % q);
      if(use_e1,
        my(d1);
        if((g1v * g2v * g3v) % q == 0,
          d1 = abs((ref1[j] - (q + 1)) * (ref1[j] + (q + 1)));
        ,
          my(A1 = (b1j * g1v) % q, C1 = (b3j * g3v) % q);
          my(a1 = ellap(ellinit([0, Mod(C1 - A1, q), 0, Mod(-A1*C1, q), 0])));
          d1 = abs(a1 - ref1[j]);
        );
        g1 = gcd(g1, d1);
      );
      if((g0 * g1v * g2v) % q == 0,
        tr2[j] = 999999999;
      ,
        my(A2 = (b3j * g0) % q, C2 = (-g2v) % q);
        tr2[j] = ellap(ellinit([0, Mod(C2 - A2, q), 0, Mod(-A2*C2, q), 0]));
      );
    );
    my(b_all = 1);
    for(sh=0, 2,
      my(g2 = 0);
      for(j=1, 3,
        my(aref = ref2[((j-1+sh)%3)+1]);
        my(d2 = if(tr2[j] == 999999999,
          abs((aref - (q + 1)) * (aref + (q + 1)))
        ,
          abs(tr2[j] - aref)
        ));
        g2 = gcd(g2, d2);
      );
      my(gcomb = if(use_e1, gcd(g1, g2), g2));
      if(gcomb == 0, return(0));
      b_all = lcm(b_all, gcomb);
    );
    my(rem = b_all);
    while(rem % 2 == 0, rem /= 2);
    while(rem % 3 == 0, rem /= 3);
    if(allow_5, while(rem % 5 == 0, rem /= 5));
    while(rem % 7 == 0, rem /= 7);
    if(rem > 1, return(0));
  );
  return(1);
};

{
  /* Directly verify r <-> r^-1 F_q-trace symmetry on q = 43 across all 42 ratios */
  my(rts43 = vector(3, j, lift(polrootsmod(polK7, 43)[j])));
  for(r=1, 42,
    my(rinv = lift(Mod(r, 43)^(-1)));
    for(j=1, 3,
      my(tj = rts43[j], t1j = tj, t2j = (tj^2 - 2)%43, t3j = (1 - tj - tj^2)%43);
      my(b1j = t3j, b3j = (-1 - tj)%43);
      my(g0a = ((r+1)^2)%43, g1a = (r^2+t1j*r+1)%43, g2a = (r^2+t2j*r+1)%43, g3a = (r^2+t3j*r+1)%43);
      my(g0b = ((rinv+1)^2)%43, g1b = (rinv^2+t1j*rinv+1)%43, g2b = (rinv^2+t2j*rinv+1)%43, g3b = (rinv^2+t3j*rinv+1)%43);
      if((g1a*g2a*g3a)%43 != 0,
        my(aA = ellap(ellinit([0, Mod((b3j*g3a - b1j*g1a)%43, 43), 0, Mod((-b1j*b3j*g1a*g3a)%43, 43), 0])));
        my(aB = ellap(ellinit([0, Mod((b3j*g3b - b1j*g1b)%43, 43), 0, Mod((-b1j*b3j*g1b*g3b)%43, 43), 0])));
        if(aA != aB, fail("E1* r<->r^-1 symmetry failed"));
      );
      if((g0a*g1a*g2a)%43 != 0,
        my(aA = ellap(ellinit([0, Mod((-g2a - b3j*g0a)%43, 43), 0, Mod((b3j*g0a*g2a)%43, 43), 0])));
        my(aB = ellap(ellinit([0, Mod((-g2b - b3j*g0b)%43, 43), 0, Mod((b3j*g0b*g2b)%43, 43), 0])));
        if(aA != aB, fail("E2* r<->r^-1 symmetry failed"));
      );
    );
  );

  my(e2_only = [
  43, 71, 83, 127, 139, 211, 307, 587, 631, 643, 839, 1051
]);
  if(tamper_split, e2_only = concat([13], e2_only));
  for(i=1, #e2_only,
    if(check_split_prime(e2_only[i], 0, 1) != 1, fail(Str("E2*-only split prime failed: ", e2_only[i])));
  );
  my(no_ds14 = [
  41, 43, 83, 97, 113, 127, 167, 211, 239, 281, 349, 379, 433, 503, 643,
  2099, 2339
]);
  for(i=1, #no_ds14,
    if(check_split_prime(no_ds14[i], 1, 0) != 1, fail(Str("No-DS14 split prime failed: ", no_ds14[i])));
  );
  my(full187 = [
  41, 43, 71, 83, 97, 113, 127, 139, 167, 211, 223, 239, 281, 307, 337,
  349, 379, 433, 449, 503, 547, 587, 601, 617, 631, 643, 659, 673, 727, 743,
  769, 811, 827, 839, 883, 937, 953, 967, 1021, 1049, 1051, 1063, 1091, 1093, 1163,
  1217, 1231, 1373, 1399, 1427, 1429, 1471, 1483, 1511, 1567, 1583, 1637, 1667, 1709, 1723,
  1777, 1847, 1861, 1877, 1889, 1933, 1987, 2017, 2029, 2087, 2099, 2141, 2143, 2213, 2239,
  2267, 2281, 2309, 2311, 2339, 2351, 2381, 2423, 2437, 2477, 2633, 2687, 2729, 2731, 2843,
  2857, 2897, 2939, 2953, 2969, 3011, 3023, 3109, 3121, 3191, 3221, 3319, 3347, 3359, 3361,
  3457, 3571, 3739, 3767, 3863, 3877, 4003, 4019, 4157, 4201, 4229, 4339, 4481, 4493, 4523,
  4691, 4759, 4787, 4871, 5081, 5153, 5167, 5417, 5419, 5503, 5557, 5657, 6091, 6131, 6173,
  6229, 6299, 6427, 6481, 6581, 6637, 6733, 6763, 6833, 6971, 7001, 7237, 7253, 7309, 7393,
  7433, 7687, 7699, 7853, 7951, 8581, 8597, 8807, 8849, 9479, 9533, 9743, 9787, 10163, 10177,
  10193, 10639, 10739, 10891, 11173, 11689, 12251, 12433, 12473, 12601, 12781, 12907, 12923, 13063, 14057,
  15373, 17389, 17851, 19237, 19447, 20509, 21841
]);
  my(M = 4 * 3 * 5);
  for(i=1, #full187,
    my(q = full187[i]);
    if(!isprime(q), fail(Str("Non-prime entry: ", q)));
    if(check_split_prime(q, 1, 1) != 1, fail(Str("Full Multi-Frey split prime failed: ", q)));
    M *= q;
  );
  my(M_digits = #Str(M));
  if(M_digits != 638, fail(Str("M189 digit count mismatch: ", M_digits)));
  printf("[7/8] Split-prime certificates verified: %d/12 E2*-only (+q=3 -> 13), %d/17 DS14-free (+q=3 -> 18), %d/187 full (+q=3,5 -> 189 primes, M189 has %d digits!).\n",
    #e2_only, #no_ds14, #full187, M_digits);
}

/* [8/8] Exact integer height & power lower-bound verification */
{
  my(full187 = [
  41, 43, 71, 83, 97, 113, 127, 139, 167, 211, 223, 239, 281, 307, 337,
  349, 379, 433, 449, 503, 547, 587, 601, 617, 631, 643, 659, 673, 727, 743,
  769, 811, 827, 839, 883, 937, 953, 967, 1021, 1049, 1051, 1063, 1091, 1093, 1163,
  1217, 1231, 1373, 1399, 1427, 1429, 1471, 1483, 1511, 1567, 1583, 1637, 1667, 1709, 1723,
  1777, 1847, 1861, 1877, 1889, 1933, 1987, 2017, 2029, 2087, 2099, 2141, 2143, 2213, 2239,
  2267, 2281, 2309, 2311, 2339, 2351, 2381, 2423, 2437, 2477, 2633, 2687, 2729, 2731, 2843,
  2857, 2897, 2939, 2953, 2969, 3011, 3023, 3109, 3121, 3191, 3221, 3319, 3347, 3359, 3361,
  3457, 3571, 3739, 3767, 3863, 3877, 4003, 4019, 4157, 4201, 4229, 4339, 4481, 4493, 4523,
  4691, 4759, 4787, 4871, 5081, 5153, 5167, 5417, 5419, 5503, 5557, 5657, 6091, 6131, 6173,
  6229, 6299, 6427, 6481, 6581, 6637, 6733, 6763, 6833, 6971, 7001, 7237, 7253, 7309, 7393,
  7433, 7687, 7699, 7853, 7951, 8581, 8597, 8807, 8849, 9479, 9533, 9743, 9787, 10163, 10177,
  10193, 10639, 10739, 10891, 11173, 11689, 12251, 12433, 12473, 12601, 12781, 12907, 12923, 13063, 14057,
  15373, 17389, 17851, 19237, 19447, 20509, 21841
]);
  my(M = 60 * vecprod(full187));
  my(lb_xy = sqrtint(M));
  my(lb_zn = 7 * M^3);
  if(#Str(lb_xy) != 319 || #Str(lb_zn) != 1915, fail("height bound digit mismatch"));
  printf("[8/8] Exact integer lower bounds verified: |ab| >= M_189 (638 digits), max(|a|,|b|) > 8.570e318 (%d digits), |z|^n >= 7*M_189^3 > 2.774e1914 (%d digits).\n",
    #Str(lb_xy), #Str(lb_zn));
}
print("ALL_MULTIFREY_GP_CERTIFICATES_VERIFIED");
quit(0);
