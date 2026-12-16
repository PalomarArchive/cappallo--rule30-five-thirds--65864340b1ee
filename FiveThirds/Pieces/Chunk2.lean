module

public import FiveThirds.Cuts

@[expose] public section

namespace Five.Cuts.Elems
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
theorem d328 (a b g t1 t3 w : Nat)
  (h0 : (((w+t1)+g) < (((a+b))+(b+(a+b)+t1))))
  (h1 : ((((b+(a+b)+t1))+(((a+b)))+t3) < (((w+t1)+g)+t3))) : False := by
  omega


theorem d330 (a b g t1 w : Nat)
  (h0 : ((((a+b)))+((b+(a+b)+t1)) < ((w+t1)+g)))
  (h1 : (((w+t1)+g) < (((a+b))+(b+(a+b)+t1)))) : False := by
  omega


theorem d332 (a b g t1 w : Nat)
  (h0 : ((((a+b)))+((b+(a+b)+t1)) < ((w+t1)+g)))
  (h1 : (((w+t1)+g) < (((a+b))+(b+(a+b)+t1)))) : False := by
  omega


theorem d334 (a b g t1 w : Nat)
  (h0 : (a+g < w))
  (h1 : (w < b))
  (h2 : (((b+(a+b)+t1)) < ((w+t1)+g)))
  (h3 : (0 < a)) : False := by
  omega


theorem d336 (a b g t1 w : Nat)
  (h0 : (((b+(a+b)+t1))+(((a+b))) < ((w+t1)+g)))
  (h1 : (((w+t1)+g) < (((a+b))+(b+(a+b)+t1)))) : False := by
  omega


theorem d338 (a b g t1 w : Nat)
  (h0 : ((b+(a+b)+t1) < (w+t1)+g))
  (h1 : (a+g < w))
  (h2 : (w < b))
  (h3 : (0 < a)) : False := by
  omega


theorem d340 (a b g t1 w : Nat)
  (h0 : (0 < a))
  (h1 : ((b+(a+b)+t1) < (w+t1)+g))
  (h2 : (a+g < w))
  (h3 : (w < b)) : False := by
  omega


theorem d344 (a b g w : Nat)
  (h0 : (w < b))
  (h1 : (0 < a))
  (h2 : ((b+(b+(a+b)+(a+b))) < ((w+g+(a+b)))+(((a+b)))))
  (h3 : (a+g < w)) : False := by
  omega


theorem d346 (a b g w : Nat)
  (h0 : ((b+(b+(a+b)+(a+b))) < ((w+g+(a+b)))+(((a+b)))))
  (h1 : (a+g < w))
  (h2 : (w < b))
  (h3 : (0 < a)) : False := by
  omega


theorem d348 (a b d g w : Nat)
  (h0 : (3*w+(a+b)+g+2*d < 2*(b+(a+b)) ∨ 3*(w+(a+b))+g < 2*(a+b)))
  (h1 : (a+g < w))
  (h2 : ((b+(b+(b+(a+b)+(a+b)))) < 2*(((w+g+(a+b)))))) : False := by
  omega


theorem d350 (a b g w : Nat)
  (h0 : (w < b))
  (h1 : (a+g < w))
  (h2 : ((b+(b+(a+b)+(a+b))) < ((w+g+(a+b)))+(((a+b)))))
  (h3 : (0 < a)) : False := by
  omega


theorem d352 (a b d g t3 w : Nat)
  (h0 : (a+g < w))
  (h1 : (w < b))
  (h2 : (3*((w+g+(a+b)))+t3+2*((d+(a+b))) < 2*(b+(b+(b+(a+b)+(a+b)))) ∨ 3*(((w+g+(a+b)))+t3) < 2*(b+(b+(a+b)+(a+b))) ∨ 3*(((w+g+(a+b)))+t3)+2*((d+(a+b))) < 2*(b+(b+(b+(a+b)+(a+b)))+(((a+b))))))
  (h3 : (0 < a))
  (h4 : ((b+(b+(a+b)+(a+b))) ≤ t3))
  (h5 : (b < w+g)) : False := by
  omega


theorem d354 (a b g w : Nat)
  (h0 : (a+g < w))
  (h1 : (w < b))
  (h2 : ((b+(b+(a+b)+(a+b))) < ((w+g+(a+b)))+(((a+b)))))
  (h3 : (0 < a)) : False := by
  omega


theorem d357 (a b d g t3 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (3*((w+g+(a+b)))+t3+2*((d+(a+b))) < 2*(b+(b+(b+(a+b)+(a+b)))) ∨ 3*(((w+g+(a+b)))+t3) < 2*(b+(b+(a+b)+(a+b))) ∨ 3*(((w+g+(a+b)))+t3)+2*((d+(a+b))) < 2*(b+(b+(b+(a+b)+(a+b)))+(((a+b))))))
  (h3 : (a+g < w))
  (h4 : (b < w+g))
  (h5 : ((((b+(b+(a+b)+(a+b))))+(b+(b+(b+(a+b)+(a+b)))+t3)) < 2*((((w+g+(a+b)))+t3)))) : False := by
  omega


theorem d359 (a b d g t3 w : Nat)
  (h0 : (0 < a))
  (h1 : ((((b+(b+(a+b)+(a+b))))+(b+(b+(b+(a+b)+(a+b)))+t3)) < 2*((((w+g+(a+b)))+t3))))
  (h2 : (3*((w+g+(a+b)))+t3+2*((d+(a+b))) < 2*(b+(b+(b+(a+b)+(a+b)))) ∨ 3*(((w+g+(a+b)))+t3) < 2*(b+(b+(a+b)+(a+b))) ∨ 3*(((w+g+(a+b)))+t3)+2*((d+(a+b))) < 2*(b+(b+(b+(a+b)+(a+b)))+(((a+b))))))
  (h3 : (w < b))
  (h4 : (a+g < w))
  (h5 : (b < w+g)) : False := by
  omega


theorem d361 (a b g t3 t4 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : ((b+(b+(b+(a+b)+(a+b)))+t3) ≤ t4))
  (h3 : (a+g < w))
  (h4 : (b < w+g))
  (h5 : (((b+(b+(a+b)+(a+b))))+t4 < (((w+g+(a+b)))+t3)+((((a+b)))))) : False := by
  omega


theorem d363 (a b d g t3 w : Nat)
  (h0 : (b ≤ t3))
  (h1 : (b < w+g))
  (h2 : (3*(((w+g+(a+b)))+t3)+(b+(b+(b+(a+b)+(a+b)))+t3)+((((a+b))))+2*(((d+(a+b)))+t3) < 2*(((b+(b+(a+b)+(a+b))))+(b+(b+(b+(a+b)+(a+b)))+t3)) ∨ 3*((((w+g+(a+b)))+t3)+(b+(b+(b+(a+b)+(a+b)))+t3))+((((a+b)))) < 2*(b+(b+(b+(a+b)+(a+b)))+t3))) : False := by
  omega


theorem d365 (a b d g t3 w : Nat)
  (h0 : (b ≤ t3))
  (h1 : (3*(((w+g+(a+b)))+t3)+(b+(b+(b+(a+b)+(a+b)))+t3)+((((a+b))))+2*(((d+(a+b)))+t3) < 2*(((b+(b+(a+b)+(a+b))))+(b+(b+(b+(a+b)+(a+b)))+t3)) ∨ 3*((((w+g+(a+b)))+t3)+(b+(b+(b+(a+b)+(a+b)))+t3))+((((a+b)))) < 2*(b+(b+(b+(a+b)+(a+b)))+t3)))
  (h2 : (b < w+g)) : False := by
  omega


theorem d370 (a b g w : Nat)
  (h0 : (a+g < w))
  (h1 : (w < b))
  (h2 : ((b+(b+(b+(b+(b+(b+(a+b)+(a+b))))))) < 2*((((((w+g+(a+b)))+(((a+b))))))))) : False := by
  omega


theorem d372 (a b g w : Nat)
  (h0 : (w < b))
  (h1 : ((b+(b+(b+(b+(b+(b+(a+b)+(a+b))))))) < 2*((((((w+g+(a+b)))+(((a+b)))))))))
  (h2 : (a+g < w)) : False := by
  omega


theorem d374 (a b g w : Nat)
  (h0 : (b+((((b+(b+(a+b)+(a+b)))))) < (((((w+g+(a+b)))+(((a+b))))))))
  (h1 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b)))))) : False := by
  omega


theorem d376 (a b d g t6 w : Nat)
  (h0 : ((b+(b+(b+(b+(b+(a+b)+(a+b)))))) < 2*(((((w+g+(a+b)))+(((a+b))))))))
  (h1 : (3*(((((w+g+(a+b)))+(((a+b))))))+t6+2*(((((d+(a+b)))))) < 2*(b+(b+(b+(b+(b+(b+(a+b)+(a+b))))))) ∨ 3*((((((w+g+(a+b)))+(((a+b))))))+t6) < 2*(b+(b+(b+(b+(b+(a+b)+(a+b)))))) ∨ 3*((((((w+g+(a+b)))+(((a+b))))))+t6)+2*(((((d+(a+b)))))) < 2*(b+(b+(b+(b+(b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))))))
  (h2 : (3*w+(a+b)+g+2*d < 2*(b+(a+b)) ∨ 3*(w+(a+b))+g < 2*(a+b)))
  (h3 : ((b+(b+(b+(b+(b+(a+b)+(a+b)))))) ≤ t6))
  (h4 : (w < b))
  (h5 : (a+g < w)) : False := by
  omega


theorem d378 (a b g w : Nat)
  (h0 : (b+((((b+(b+(a+b)+(a+b)))))) < (((((w+g+(a+b)))+(((a+b))))))))
  (h1 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b)))))) : False := by
  omega


theorem d381 (a b g t6 w : Nat)
  (h0 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b))))))
  (h1 : ((b+(b+(b+(b+(b+(a+b)+(a+b))))))+t6 < (((((w+g+(a+b)))+(((a+b))))))+((((b+(b+(a+b)+(a+b))))))))
  (h2 : (b < w+g))
  (h3 : (a+g < w))
  (h4 : (w < b))
  (h5 : (b ≤ t6))
  (h6 : ((((((b+(b+(a+b)+(a+b))))))+b+t6) < ((((((w+g+(a+b)))+(((a+b))))))+t6) ∨ ((b+(b+(b+(b+(b+(a+b)+(a+b)))))))+(b+(b+(b+(b+(b+(b+(a+b)+(a+b))))))+t6) < ((((((w+g+(a+b)))+(((a+b))))))+t6)+(((((b+(b+(a+b)+(a+b))))))+b+t6))) : False := by
  omega


theorem d383 (a b g t6 w : Nat)
  (h0 : (b < w+g))
  (h1 : (b ≤ t6))
  (h2 : ((((((b+(b+(a+b)+(a+b))))))+b+t6) < ((((((w+g+(a+b)))+(((a+b))))))+t6) ∨ ((b+(b+(b+(b+(b+(a+b)+(a+b)))))))+(b+(b+(b+(b+(b+(b+(a+b)+(a+b))))))+t6) < ((((((w+g+(a+b)))+(((a+b))))))+t6)+(((((b+(b+(a+b)+(a+b))))))+b+t6)))
  (h3 : (w < b))
  (h4 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b))))))
  (h5 : ((b+(b+(b+(b+(b+(a+b)+(a+b))))))+t6 < (((((w+g+(a+b)))+(((a+b))))))+((((b+(b+(a+b)+(a+b))))))))
  (h6 : (a+g < w)) : False := by
  omega


theorem d385 (a b g t6 w : Nat)
  (h0 : (((b+(b+(b+(b+(b+(a+b)+(a+b)))))))+(((((b+(b+(a+b)+(a+b))))))+b+t6) < ((((((w+g+(a+b)))+(((a+b))))))+t6)))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : (b ≤ t6))
  (h4 : ((b+(b+(b+(b+(b+(a+b)+(a+b))))))+t6 < (((((w+g+(a+b)))+(((a+b))))))+((((b+(b+(a+b)+(a+b))))))))
  (h5 : (a+g < w)) : False := by
  omega


theorem d387 (a b g t6 w : Nat)
  (h0 : (b < w+g))
  (h1 : (w < b))
  (h2 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b))))))
  (h3 : (a+g < w))
  (h4 : ((b+(b+(b+(b+(b+(a+b)+(a+b))))))+t6 < (((((w+g+(a+b)))+(((a+b))))))+((((b+(b+(a+b)+(a+b))))))))
  (h5 : (b ≤ t6))
  (h6 : ((((((b+(b+(a+b)+(a+b))))))+b+t6) < ((((((w+g+(a+b)))+(((a+b))))))+t6) ∨ ((b+(b+(b+(b+(b+(a+b)+(a+b)))))))+(b+(b+(b+(b+(b+(b+(a+b)+(a+b))))))+t6) < ((((((w+g+(a+b)))+(((a+b))))))+t6)+(((((b+(b+(a+b)+(a+b))))))+b+t6))) : False := by
  omega


theorem d389 (a b g t6 w : Nat)
  (h0 : (b < w+g))
  (h1 : (w < b))
  (h2 : ((b+(b+(b+(b+(b+(a+b)+(a+b))))))+t6 < (((((w+g+(a+b)))+(((a+b))))))+((((b+(b+(a+b)+(a+b))))))))
  (h3 : (b ≤ t6))
  (h4 : (((b+(b+(b+(b+(b+(a+b)+(a+b)))))))+(((((b+(b+(a+b)+(a+b))))))+b+t6) < ((((((w+g+(a+b)))+(((a+b))))))+t6)))
  (h5 : (a+g < w)) : False := by
  omega


theorem d391 (a b g t6 w : Nat)
  (h0 : (b ≤ t6))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : (b < w+g))
  (h4 : ((b+(b+(b+(b+(b+(a+b)+(a+b))))))+t6 < (((((w+g+(a+b)))+(((a+b))))))+((((b+(b+(a+b)+(a+b))))))))
  (h5 : (((b+(b+(b+(b+(b+(a+b)+(a+b)))))))+(((((b+(b+(a+b)+(a+b))))))+b+t6) < ((((((w+g+(a+b)))+(((a+b))))))+t6))) : False := by
  omega


theorem d393 (a b g t6 w : Nat)
  (h0 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b))))))
  (h1 : ((((((b+(b+(a+b)+(a+b))))))+b+t6) < ((((((w+g+(a+b)))+(((a+b))))))+t6))) : False := by
  omega


theorem d395 (a b g t6 w : Nat)
  (h0 : ((((((b+(b+(a+b)+(a+b))))))+b+t6) < ((((((w+g+(a+b)))+(((a+b))))))+t6)))
  (h1 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b)))))) : False := by
  omega


theorem d397 (a b g w : Nat)
  (h0 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b))))))
  (h1 : (b+((((b+(b+(a+b)+(a+b)))))) < (((((w+g+(a+b)))+(((a+b)))))))) : False := by
  omega


theorem d399 (a b g w : Nat)
  (h0 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b))))))
  (h1 : (b+((((b+(b+(a+b)+(a+b)))))) < (((((w+g+(a+b)))+(((a+b)))))))) : False := by
  omega


theorem d401 (a b g w : Nat)
  (h0 : (a+g < w))
  (h1 : (0 < a))
  (h2 : (w < b))
  (h3 : (((((b+(b+(a+b)+(a+b)))))) < (((((w+g+(a+b)))+(((a+b)))))))) : False := by
  omega


theorem d403 (a b g w : Nat)
  (h0 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b))))))
  (h1 : (((((b+(b+(a+b)+(a+b))))))+b < (((((w+g+(a+b)))+(((a+b)))))))) : False := by
  omega


theorem d406 (a b g w : Nat)
  (h0 : (a+g < w))
  (h1 : (((b+(b+(b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+b) < (((((w+g+(a+b)))+(((a+b))))))+(b+(b+(b+(b+(b+(a+b)+(a+b))))))))
  (h2 : (0 < a))
  (h3 : (w < b)) : False := by
  omega


theorem d408 (a b g w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (((b+(b+(b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+b) < (((((w+g+(a+b)))+(((a+b))))))+(b+(b+(b+(b+(b+(a+b)+(a+b))))))))
  (h3 : (a+g < w)) : False := by
  omega


theorem d410 (a b d g w : Nat)
  (h0 : (((b+(b+(b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+b) < (((((w+g+(a+b)))+(((a+b))))))))
  (h1 : (3*w+(a+b)+g+2*d < 2*(b+(a+b)) ∨ 3*(w+(a+b))+g < 2*(a+b)))
  (h2 : (a+g < w))
  (h3 : ((b+(b+(b+(b+(b+(a+b)+(a+b)))))) < 2*(((((w+g+(a+b)))+(((a+b))))))))
  (h4 : (w < b)) : False := by
  omega


theorem d412 (a b g w : Nat)
  (h0 : (((b+(b+(b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+b) < (((((w+g+(a+b)))+(((a+b))))))+(b+(b+(b+(b+(b+(a+b)+(a+b))))))))
  (h1 : (a+g < w))
  (h2 : (0 < a))
  (h3 : (w < b)) : False := by
  omega


theorem d414 (a b d g w : Nat)
  (h0 : ((b+(b+(b+(b+(b+(a+b)+(a+b)))))) < 2*(((((w+g+(a+b)))+(((a+b))))))))
  (h1 : (((b+(b+(b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+b) < (((((w+g+(a+b)))+(((a+b))))))))
  (h2 : (3*w+(a+b)+g+2*d < 2*(b+(a+b)) ∨ 3*(w+(a+b))+g < 2*(a+b)))
  (h3 : (a+g < w))
  (h4 : (w < b)) : False := by
  omega


theorem d416 (a b g w : Nat)
  (h0 : (w < b))
  (h1 : (0 < a))
  (h2 : (a+g < w))
  (h3 : (((b+(b+(b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+b) < (((((w+g+(a+b)))+(((a+b))))))+(b+(b+(b+(b+(b+(a+b)+(a+b)))))))) : False := by
  omega


theorem d418 (a b d g w : Nat)
  (h0 : ((b+(b+(b+(b+(b+(a+b)+(a+b)))))) < 2*(((((w+g+(a+b)))+(((a+b))))))))
  (h1 : (w < b))
  (h2 : (((b+(b+(b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+b) < (((((w+g+(a+b)))+(((a+b))))))))
  (h3 : (3*w+(a+b)+g+2*d < 2*(b+(a+b)) ∨ 3*(w+(a+b))+g < 2*(a+b)))
  (h4 : (a+g < w)) : False := by
  omega


theorem d420 (a b d g w : Nat)
  (h0 : (3*w+(a+b)+g+2*d < 2*(b+(a+b)) ∨ 3*(w+(a+b))+g < 2*(a+b)))
  (h1 : ((b+(b+(b+(b+(b+(a+b)+(a+b)))))) < 2*(((((w+g+(a+b)))+(((a+b))))))))
  (h2 : (a+g < w))
  (h3 : (w < b))
  (h4 : (((b+(b+(b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+b) < (((((w+g+(a+b)))+(((a+b)))))))) : False := by
  omega


theorem d422 (a b g w : Nat)
  (h0 : (((((b+(b+(a+b)+(a+b)))))+b) < (((((w+g+(a+b)))+(((a+b))))))))
  (h1 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b)))))) : False := by
  omega


theorem d424 (a b g w : Nat)
  (h0 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b))))))
  (h1 : (((((b+(b+(a+b)+(a+b)))))+b) < (((((w+g+(a+b)))+(((a+b)))))))) : False := by
  omega


theorem d426 (a b g w : Nat)
  (h0 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b))))))
  (h1 : (b+(((b+(b+(a+b)+(a+b))))) < ((((w+g+(a+b)))+(((a+b))))))) : False := by
  omega


theorem d428 (a b d g t5 w : Nat)
  (h0 : (b < w+g))
  (h1 : (3*((((w+g+(a+b)))+(((a+b)))))+t5+2*((((d+(a+b))))) < 2*(b+(b+(b+(b+(b+(a+b)+(a+b)))))) ∨ 3*(((((w+g+(a+b)))+(((a+b)))))+t5) < 2*(b+(b+(b+(b+(a+b)+(a+b))))) ∨ 3*(((((w+g+(a+b)))+(((a+b)))))+t5)+2*((((d+(a+b))))) < 2*(b+(b+(b+(b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))))))
  (h2 : (w < b))
  (h3 : (0 < a))
  (h4 : ((b+(b+(b+(b+(a+b)+(a+b))))) ≤ t5))
  (h5 : (a+g < w)) : False := by
  omega


theorem d430 (a b g w : Nat)
  (h0 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b))))))
  (h1 : (b+(((b+(b+(a+b)+(a+b))))) < ((((w+g+(a+b)))+(((a+b))))))) : False := by
  omega


theorem d433 (a b g t5 w : Nat)
  (h0 : (w < b))
  (h1 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b))))))
  (h2 : ((b+(b+(b+(b+(a+b)+(a+b)))))+t5 < ((((w+g+(a+b)))+(((a+b)))))+(((b+(b+(a+b)+(a+b)))))))
  (h3 : (a+g < w))
  (h4 : (0 < a))
  (h5 : (b < w+g))
  (h6 : (((((b+(b+(a+b)+(a+b)))))+b+t5) < (((((w+g+(a+b)))+(((a+b)))))+t5) ∨ ((b+(b+(b+(b+(a+b)+(a+b))))))+(b+(b+(b+(b+(b+(a+b)+(a+b)))))+t5) < (((((w+g+(a+b)))+(((a+b)))))+t5)+((((b+(b+(a+b)+(a+b)))))+b+t5))) : False := by
  omega


theorem d435 (a b g t5 w : Nat)
  (h0 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b))))))
  (h1 : (b < w+g))
  (h2 : (0 < a))
  (h3 : (a+g < w))
  (h4 : (w < b))
  (h5 : (((((b+(b+(a+b)+(a+b)))))+b+t5) < (((((w+g+(a+b)))+(((a+b)))))+t5) ∨ ((b+(b+(b+(b+(a+b)+(a+b))))))+(b+(b+(b+(b+(b+(a+b)+(a+b)))))+t5) < (((((w+g+(a+b)))+(((a+b)))))+t5)+((((b+(b+(a+b)+(a+b)))))+b+t5)))
  (h6 : ((b+(b+(b+(b+(a+b)+(a+b)))))+t5 < ((((w+g+(a+b)))+(((a+b)))))+(((b+(b+(a+b)+(a+b))))))) : False := by
  omega


theorem d437 (a b g t5 w : Nat)
  (h0 : (0 < a))
  (h1 : (a+g < w))
  (h2 : (((b+(b+(b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+b+t5) < (((((w+g+(a+b)))+(((a+b)))))+t5)))
  (h3 : (b < w+g))
  (h4 : (w < b)) : False := by
  omega


theorem d439 (a b g t5 w : Nat)
  (h0 : ((b+(b+(b+(b+(a+b)+(a+b)))))+t5 < ((((w+g+(a+b)))+(((a+b)))))+(((b+(b+(a+b)+(a+b)))))))
  (h1 : (0 < a))
  (h2 : (b < w+g))
  (h3 : (a+g < w))
  (h4 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b))))))
  (h5 : (w < b))
  (h6 : (((((b+(b+(a+b)+(a+b)))))+b+t5) < (((((w+g+(a+b)))+(((a+b)))))+t5) ∨ ((b+(b+(b+(b+(a+b)+(a+b))))))+(b+(b+(b+(b+(b+(a+b)+(a+b)))))+t5) < (((((w+g+(a+b)))+(((a+b)))))+t5)+((((b+(b+(a+b)+(a+b)))))+b+t5))) : False := by
  omega


theorem d441 (a b g t5 w : Nat)
  (h0 : (w < b))
  (h1 : (((b+(b+(b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+b+t5) < (((((w+g+(a+b)))+(((a+b)))))+t5)))
  (h2 : (0 < a))
  (h3 : (a+g < w))
  (h4 : (b < w+g)) : False := by
  omega


theorem d443 (a b g t5 w : Nat)
  (h0 : (w < b))
  (h1 : (b < w+g))
  (h2 : (0 < a))
  (h3 : (((b+(b+(b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+b+t5) < (((((w+g+(a+b)))+(((a+b)))))+t5)))
  (h4 : (a+g < w)) : False := by
  omega


theorem d445 (a b g t5 w : Nat)
  (h0 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b))))))
  (h1 : (((((b+(b+(a+b)+(a+b)))))+b+t5) < (((((w+g+(a+b)))+(((a+b)))))+t5))) : False := by
  omega


theorem d447 (a b g t5 w : Nat)
  (h0 : (((((b+(b+(a+b)+(a+b)))))+b+t5) < (((((w+g+(a+b)))+(((a+b)))))+t5)))
  (h1 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b)))))) : False := by
  omega


theorem d449 (a b g w : Nat)
  (h0 : (b+(((b+(b+(a+b)+(a+b))))) < ((((w+g+(a+b)))+(((a+b)))))))
  (h1 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b)))))) : False := by
  omega


theorem d451 (a b g w : Nat)
  (h0 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b))))))
  (h1 : (b+(((b+(b+(a+b)+(a+b))))) < ((((w+g+(a+b)))+(((a+b))))))) : False := by
  omega


theorem d453 (a b g w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : ((((b+(b+(a+b)+(a+b))))) < ((((w+g+(a+b)))+(((a+b))))))) : False := by
  omega


theorem d455 (a b g w : Nat)
  (h0 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b))))))
  (h1 : ((((b+(b+(a+b)+(a+b)))))+b < ((((w+g+(a+b)))+(((a+b))))))) : False := by
  omega


theorem d458 (a b g w : Nat)
  (h0 : ((((b+(b+(a+b)+(a+b))))+b) < ((((w+g+(a+b)))+(((a+b))))) ∨ ((b+(b+(b+(a+b)+(a+b)))))+(b+(b+(b+(b+(a+b)+(a+b))))) < ((((w+g+(a+b)))+(((a+b)))))+(((b+(b+(a+b)+(a+b))))+b)))
  (h1 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b))))))
  (h2 : (((((w+g+(a+b)))+(((a+b))))) < (b+(b+(b+(b+(a+b)+(a+b))))))) : False := by
  omega


theorem d460 (a b g w : Nat)
  (h0 : (((((w+g+(a+b)))+(((a+b))))) < (b+(b+(b+(b+(a+b)+(a+b)))))))
  (h1 : ((((b+(b+(a+b)+(a+b))))+b) < ((((w+g+(a+b)))+(((a+b))))) ∨ ((b+(b+(b+(a+b)+(a+b)))))+(b+(b+(b+(b+(a+b)+(a+b))))) < ((((w+g+(a+b)))+(((a+b)))))+(((b+(b+(a+b)+(a+b))))+b)))
  (h2 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b)))))) : False := by
  omega


theorem d462 (a b g w : Nat)
  (h0 : (b < w+g))
  (h1 : (a+g < w))
  (h2 : (((b+(b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+b) < ((((w+g+(a+b)))+(((a+b)))))))
  (h3 : (0 < a))
  (h4 : (w < b)) : False := by
  omega


theorem d464 (a b g w : Nat)
  (h0 : ((((b+(b+(a+b)+(a+b))))+b) < ((((w+g+(a+b)))+(((a+b))))) ∨ ((b+(b+(b+(a+b)+(a+b)))))+(b+(b+(b+(b+(a+b)+(a+b))))) < ((((w+g+(a+b)))+(((a+b)))))+(((b+(b+(a+b)+(a+b))))+b)))
  (h1 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b))))))
  (h2 : (((((w+g+(a+b)))+(((a+b))))) < (b+(b+(b+(b+(a+b)+(a+b))))))) : False := by
  omega


theorem d466 (a b g w : Nat)
  (h0 : (w < b))
  (h1 : (((b+(b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+b) < ((((w+g+(a+b)))+(((a+b)))))))
  (h2 : (0 < a))
  (h3 : (a+g < w))
  (h4 : (b < w+g)) : False := by
  omega


theorem d468 (a b g w : Nat)
  (h0 : ((((b+(b+(a+b)+(a+b))))+b) < ((((w+g+(a+b)))+(((a+b))))) ∨ ((b+(b+(b+(a+b)+(a+b)))))+(b+(b+(b+(b+(a+b)+(a+b))))) < ((((w+g+(a+b)))+(((a+b)))))+(((b+(b+(a+b)+(a+b))))+b)))
  (h1 : (((((w+g+(a+b)))+(((a+b))))) < (b+(b+(b+(b+(a+b)+(a+b)))))))
  (h2 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b)))))) : False := by
  omega


theorem d470 (a b g w : Nat)
  (h0 : (((b+(b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+b) < ((((w+g+(a+b)))+(((a+b)))))))
  (h1 : (0 < a))
  (h2 : (w < b))
  (h3 : (b < w+g))
  (h4 : (a+g < w)) : False := by
  omega


theorem d472 (a b g w : Nat)
  (h0 : (a+g < w))
  (h1 : (b < w+g))
  (h2 : (0 < a))
  (h3 : (((b+(b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+b) < ((((w+g+(a+b)))+(((a+b)))))))
  (h4 : (w < b)) : False := by
  omega


theorem d474 (a b g w : Nat)
  (h0 : ((((b+(b+(a+b)+(a+b))))+b) < ((((w+g+(a+b)))+(((a+b)))))))
  (h1 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b)))))) : False := by
  omega


theorem d476 (a b g w : Nat)
  (h0 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b))))))
  (h1 : ((((b+(b+(a+b)+(a+b))))+b) < ((((w+g+(a+b)))+(((a+b))))))) : False := by
  omega


theorem d478 (a b g w : Nat)
  (h0 : (b+((b+(b+(a+b)+(a+b)))) < (((w+g+(a+b)))+(((a+b))))))
  (h1 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b)))))) : False := by
  omega


theorem d480 (a b d g t4 w : Nat)
  (h0 : (a+g < w))
  (h1 : (b < w+g))
  (h2 : (0 < a))
  (h3 : (w < b))
  (h4 : (3*(((w+g+(a+b)))+(((a+b))))+t4+2*(((d+(a+b)))) < 2*(b+(b+(b+(b+(a+b)+(a+b))))) ∨ 3*((((w+g+(a+b)))+(((a+b))))+t4) < 2*(b+(b+(b+(a+b)+(a+b)))) ∨ 3*((((w+g+(a+b)))+(((a+b))))+t4)+2*(((d+(a+b)))) < 2*(b+(b+(b+(b+(a+b)+(a+b))))+((b+(b+(a+b)+(a+b)))))))
  (h5 : ((b+(b+(b+(a+b)+(a+b)))) ≤ t4)) : False := by
  omega


theorem d482 (a b g w : Nat)
  (h0 : (b+((b+(b+(a+b)+(a+b)))) < (((w+g+(a+b)))+(((a+b))))))
  (h1 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b)))))) : False := by
  omega


theorem d485 (a b d g t4 w : Nat)
  (h0 : ((b+(b+(b+(a+b)+(a+b))))+t4 < (((w+g+(a+b)))+(((a+b))))+((b+(b+(a+b)+(a+b))))))
  (h1 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b))))))
  (h2 : (3*w+(a+b)+g+2*d < 2*(b+(a+b)) ∨ 3*(w+(a+b))+g < 2*(a+b)))
  (h3 : (a+g < w))
  (h4 : (w < b))
  (h5 : ((((b+(b+(a+b)+(a+b))))+b+t4) < ((((w+g+(a+b)))+(((a+b))))+t4) ∨ ((b+(b+(b+(a+b)+(a+b)))))+(b+(b+(b+(b+(a+b)+(a+b))))+t4) < ((((w+g+(a+b)))+(((a+b))))+t4)+(((b+(b+(a+b)+(a+b))))+b+t4)))
  (h6 : ((((b+(b+(b+(a+b)+(a+b)))))+(b+(b+(b+(b+(a+b)+(a+b))))+t4)) < 2*(((((w+g+(a+b)))+(((a+b))))+t4)))) : False := by
  omega


theorem d487 (a b d g t4 w : Nat)
  (h0 : ((((b+(b+(a+b)+(a+b))))+b+t4) < ((((w+g+(a+b)))+(((a+b))))+t4) ∨ ((b+(b+(b+(a+b)+(a+b)))))+(b+(b+(b+(b+(a+b)+(a+b))))+t4) < ((((w+g+(a+b)))+(((a+b))))+t4)+(((b+(b+(a+b)+(a+b))))+b+t4)))
  (h1 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b))))))
  (h2 : (a+g < w))
  (h3 : ((b+(b+(b+(a+b)+(a+b))))+t4 < (((w+g+(a+b)))+(((a+b))))+((b+(b+(a+b)+(a+b))))))
  (h4 : (3*w+(a+b)+g+2*d < 2*(b+(a+b)) ∨ 3*(w+(a+b))+g < 2*(a+b)))
  (h5 : (w < b))
  (h6 : ((((b+(b+(b+(a+b)+(a+b)))))+(b+(b+(b+(b+(a+b)+(a+b))))+t4)) < 2*(((((w+g+(a+b)))+(((a+b))))+t4)))) : False := by
  omega


end Five.Cuts.Elems
