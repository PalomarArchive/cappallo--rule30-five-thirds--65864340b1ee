module

public import FiveThirds.Cuts

@[expose] public section

namespace Five.Cuts.Elems
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
theorem d3 (a b w : Nat)
  (h0 : (w < b))
  (h1 : (0 < a))
  (h2 : ((b+(a+b)) < 2*w)) : False := by
  omega


theorem d5 (a b w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : ((b+(a+b)) < 2*w)) : False := by
  omega


theorem d7 (a b g w : Nat)
  (h0 : (b+(g+a) < w))
  (h1 : (b < w+g))
  (h2 : (0 < a))
  (h3 : (w < b)) : False := by
  omega


theorem d10 (a b g t1 w : Nat)
  (h0 : (w < b))
  (h1 : (b+(g+a) < w+(a+b)))
  (h2 : ((b+(a+b)+t1) < (w+t1)+((g+a)))) : False := by
  omega


theorem d12 (a b g t1 w : Nat)
  (h0 : (b+(g+a) < w+(a+b)))
  (h1 : ((b+(a+b)+t1) < (w+t1)+((g+a))))
  (h2 : (w < b)) : False := by
  omega


theorem d15 (a b g t1 w : Nat)
  (h0 : (b+(g+a) < w+(a+b)))
  (h1 : (((b+(a+b)+t1)) < ((w+t1))+(((g+a)))))
  (h2 : (w < b)) : False := by
  omega


theorem d17 (a b g t1 w : Nat)
  (h0 : (((b+(a+b)+t1)) < ((w+t1))+(((g+a)))))
  (h1 : (b+(g+a) < w+(a+b)))
  (h2 : (w < b)) : False := by
  omega


theorem d19 (a b g t1 w : Nat)
  (h0 : (w < b))
  (h1 : (b+(g+a) < w+(a+b)))
  (h2 : (((b+(a+b)+t1)) < ((w+t1))+(((g+a))))) : False := by
  omega


theorem d21 (a b g t1 w : Nat)
  (h0 : (w < b))
  (h1 : (((b+(a+b)+t1)) < ((w+t1))+(((g+a)))))
  (h2 : (b+(g+a) < w+(a+b))) : False := by
  omega


theorem d23 (a b g t1 w : Nat)
  (h0 : (w < b))
  (h1 : (b+(g+a) < w+(a+b)))
  (h2 : (((b+(a+b)+t1)) < ((w+t1))+(((g+a))))) : False := by
  omega


theorem d25 (a b g t1 w : Nat)
  (h0 : (((b+(a+b)+t1)) < ((w+t1))+(((g+a)))))
  (h1 : (w < b))
  (h2 : (b+(g+a) < w+(a+b))) : False := by
  omega


theorem d27 (a b g t1 w : Nat)
  (h0 : ((b+(a+b)+t1) < (w+t1)+((g+a))))
  (h1 : (w < b))
  (h2 : (b+(g+a) < w+(a+b))) : False := by
  omega


theorem d29 (a b d g t1 t2 w : Nat)
  (h0 : (b < w+g))
  (h1 : (b+(g+a) < w+(a+b)))
  (h2 : (w < b))
  (h3 : (0 < a))
  (h4 : ((b+(a+b)+t1) ≤ t2))
  (h5 : (3*(w+t1)+t2+2*(d+t1) < 2*(b+(b+(a+b)+t1)) ∨ 3*((w+t1)+t2) < 2*(b+(a+b)+t1) ∨ 3*((w+t1)+t2)+2*(d+t1) < 2*(b+(b+(a+b)+t1)+((g+a)))))
  (h6 : ((a+b) ≤ t1)) : False := by
  omega


theorem d31 (a b g t1 w : Nat)
  (h0 : (b+(g+a) < w+(a+b)))
  (h1 : (w < b))
  (h2 : ((b+(a+b)+t1) < (w+t1)+((g+a)))) : False := by
  omega


theorem d34 (a b d g t1 t2 w : Nat)
  (h0 : ((a+b) ≤ t1))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : (b+(g+a) < w+(a+b)))
  (h4 : (0 < a))
  (h5 : (3*(w+t1)+t2+2*(d+t1) < 2*(b+(b+(a+b)+t1)) ∨ 3*((w+t1)+t2) < 2*(b+(a+b)+t1) ∨ 3*((w+t1)+t2)+2*(d+t1) < 2*(b+(b+(a+b)+t1)+((g+a)))))
  (h6 : ((((b+(a+b)+t1))+(b+(b+(a+b)+t1)+t2)) < 2*(((w+t1)+t2)))) : False := by
  omega


theorem d36 (a b d g t1 t2 w : Nat)
  (h0 : (b < w+g))
  (h1 : (0 < a))
  (h2 : (w < b))
  (h3 : ((a+b) ≤ t1))
  (h4 : ((((b+(a+b)+t1))+(b+(b+(a+b)+t1)+t2)) < 2*(((w+t1)+t2))))
  (h5 : (3*(w+t1)+t2+2*(d+t1) < 2*(b+(b+(a+b)+t1)) ∨ 3*((w+t1)+t2) < 2*(b+(a+b)+t1) ∨ 3*((w+t1)+t2)+2*(d+t1) < 2*(b+(b+(a+b)+t1)+((g+a)))))
  (h6 : (b+(g+a) < w+(a+b))) : False := by
  omega


theorem d38 (a b g t1 t2 t3 w : Nat)
  (h0 : (b+(g+a) < w+(a+b)))
  (h1 : (b < w+g))
  (h2 : (0 < a))
  (h3 : ((b+(b+(a+b)+t1)+t2) ≤ t3))
  (h4 : ((a+b) ≤ t1))
  (h5 : (w < b))
  (h6 : (((b+(a+b)+t1))+t3 < ((w+t1)+t2)+(((g+a))))) : False := by
  omega


theorem d40 (a b d g t1 t2 w : Nat)
  (h0 : (3*((w+t1)+t2)+(b+(b+(a+b)+t1)+t2)+(((g+a)))+2*((d+t1)+t2) < 2*(((b+(a+b)+t1))+(b+(b+(a+b)+t1)+t2)) ∨ 3*(((w+t1)+t2)+(b+(b+(a+b)+t1)+t2))+(((g+a))) < 2*(b+(b+(a+b)+t1)+t2)))
  (h1 : (b ≤ t2))
  (h2 : (b < w+g))
  (h3 : (w < b))
  (h4 : (b+(g+a) < w+(a+b)))
  (h5 : ((a+b) ≤ t1)) : False := by
  omega


theorem d42 (a b d g t1 t2 w : Nat)
  (h0 : (b ≤ t2))
  (h1 : (3*((w+t1)+t2)+(b+(b+(a+b)+t1)+t2)+(((g+a)))+2*((d+t1)+t2) < 2*(((b+(a+b)+t1))+(b+(b+(a+b)+t1)+t2)) ∨ 3*(((w+t1)+t2)+(b+(b+(a+b)+t1)+t2))+(((g+a))) < 2*(b+(b+(a+b)+t1)+t2)))
  (h2 : ((a+b) ≤ t1))
  (h3 : (w < b))
  (h4 : (b+(g+a) < w+(a+b)))
  (h5 : (b < w+g)) : False := by
  omega


theorem d46 (a b d g t1 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : ((g+a) < w ∨ b+(a+b) < w+(g+a)))
  (h3 : (b < w+g))
  (h4 : (3*(w+t1)+((g+a))+2*(d+t1) < 2*(b+(b+(a+b)+t1)) ∨ 3*(w+t1)+((g+a)) < 2*(b+(a+b)+t1)))
  (h5 : (b+(g+a) < w+(a+b)))
  (h6 : ((b+(b+(b+(b+(a+b)+t1)))) < 2*((((w+t1)+((g+a))))))) : False := by
  omega


theorem d48 (a b d g t1 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : ((g+a) < w ∨ b+(a+b) < w+(g+a)))
  (h3 : ((b+(b+(b+(b+(a+b)+t1)))) < 2*((((w+t1)+((g+a)))))))
  (h4 : (b < w+g))
  (h5 : (3*(w+t1)+((g+a))+2*(d+t1) < 2*(b+(b+(a+b)+t1)) ∨ 3*(w+t1)+((g+a)) < 2*(b+(a+b)+t1)))
  (h6 : (b+(g+a) < w+(a+b))) : False := by
  omega


theorem d50 (a b g t1 w : Nat)
  (h0 : (((w+t1)+((g+a))) < (b+(b+(a+b)+t1))))
  (h1 : (b+(((b+(a+b)+t1))) < (((w+t1)+((g+a)))))) : False := by
  omega


theorem d52 (a b d g t1 t4 w : Nat)
  (h0 : (b < w+g))
  (h1 : (0 < a))
  (h2 : (3*(((w+t1)+((g+a))))+t4+2*(((d+t1))) < 2*(b+(b+(b+(b+(a+b)+t1)))) ∨ 3*((((w+t1)+((g+a))))+t4) < 2*(b+(b+(b+(a+b)+t1))) ∨ 3*((((w+t1)+((g+a))))+t4)+2*(((d+t1))) < 2*(b+(b+(b+(b+(a+b)+t1)))+(((b+(a+b)+t1))))))
  (h3 : (b+(g+a) < w+(a+b)))
  (h4 : ((g+a) < w ∨ b+(a+b) < w+(g+a)))
  (h5 : ((b+(b+(b+(a+b)+t1))) < 2*(((w+t1)+((g+a))))))
  (h6 : (w < b))
  (h7 : ((b+(b+(b+(a+b)+t1))) ≤ t4))
  (h8 : ((((b+(a+b)+t1))) < (((w+t1)+((g+a)))) ∨ b+(b+(b+(b+(a+b)+t1))) < (((w+t1)+((g+a))))+(((b+(a+b)+t1))))) : False := by
  omega


theorem d54 (a b g t1 w : Nat)
  (h0 : (((w+t1)+((g+a))) < (b+(b+(a+b)+t1))))
  (h1 : (b+(((b+(a+b)+t1))) < (((w+t1)+((g+a)))))) : False := by
  omega


theorem d57 (a b d g t1 t4 w : Nat)
  (h0 : (w < b))
  (h1 : (3*(((w+t1)+((g+a))))+t4+2*(((d+t1))) < 2*(b+(b+(b+(b+(a+b)+t1)))) ∨ 3*((((w+t1)+((g+a))))+t4) < 2*(b+(b+(b+(a+b)+t1))) ∨ 3*((((w+t1)+((g+a))))+t4)+2*(((d+t1))) < 2*(b+(b+(b+(b+(a+b)+t1)))+(((b+(a+b)+t1))))))
  (h2 : ((g+a) < w ∨ b+(a+b) < w+(g+a)))
  (h3 : (b+(g+a) < w+(a+b)))
  (h4 : ((b+(b+(b+(a+b)+t1)))+t4 < (((w+t1)+((g+a))))+(((b+(a+b)+t1)))))
  (h5 : (b < w+g))
  (h6 : (0 < a))
  (h7 : ((((b+(b+(b+(a+b)+t1))))+(b+(b+(b+(b+(a+b)+t1)))+t4)) < 2*(((((w+t1)+((g+a))))+t4)))) : False := by
  omega


theorem d59 (a b d g t1 t4 w : Nat)
  (h0 : ((g+a) < w ∨ b+(a+b) < w+(g+a)))
  (h1 : (w < b))
  (h2 : (3*(((w+t1)+((g+a))))+t4+2*(((d+t1))) < 2*(b+(b+(b+(b+(a+b)+t1)))) ∨ 3*((((w+t1)+((g+a))))+t4) < 2*(b+(b+(b+(a+b)+t1))) ∨ 3*((((w+t1)+((g+a))))+t4)+2*(((d+t1))) < 2*(b+(b+(b+(b+(a+b)+t1)))+(((b+(a+b)+t1))))))
  (h3 : ((b+(b+(b+(a+b)+t1)))+t4 < (((w+t1)+((g+a))))+(((b+(a+b)+t1)))))
  (h4 : (b < w+g))
  (h5 : ((((b+(b+(b+(a+b)+t1))))+(b+(b+(b+(b+(a+b)+t1)))+t4)) < 2*(((((w+t1)+((g+a))))+t4))))
  (h6 : (0 < a))
  (h7 : (b+(g+a) < w+(a+b))) : False := by
  omega


theorem d61 (a b g t1 t4 w : Nat)
  (h0 : (b < w+g))
  (h1 : ((b+(b+(b+(a+b)+t1)))+t4 < (((w+t1)+((g+a))))+(((b+(a+b)+t1)))))
  (h2 : (w < b))
  (h3 : (b ≤ t4))
  (h4 : (b+(g+a) < w+(a+b)))
  (h5 : (((b+(b+(b+(a+b)+t1))))+((((b+(a+b)+t1)))+b+t4) < ((((w+t1)+((g+a))))+t4))) : False := by
  omega


theorem d63 (a b d g t1 t4 w : Nat)
  (h0 : (3*(((w+t1)+((g+a))))+t4+2*(((d+t1))) < 2*(b+(b+(b+(b+(a+b)+t1)))) ∨ 3*((((w+t1)+((g+a))))+t4) < 2*(b+(b+(b+(a+b)+t1))) ∨ 3*((((w+t1)+((g+a))))+t4)+2*(((d+t1))) < 2*(b+(b+(b+(b+(a+b)+t1)))+(((b+(a+b)+t1))))))
  (h1 : ((b+(b+(b+(a+b)+t1)))+t4 < (((w+t1)+((g+a))))+(((b+(a+b)+t1)))))
  (h2 : (0 < a))
  (h3 : (b < w+g))
  (h4 : (b+(g+a) < w+(a+b)))
  (h5 : (w < b))
  (h6 : (((w+t1)+((g+a))) < (b+(b+(a+b)+t1))))
  (h7 : ((g+a) < w ∨ b+(a+b) < w+(g+a)))
  (h8 : (((((b+(a+b)+t1)))+b+t4) < ((((w+t1)+((g+a))))+t4) ∨ ((b+(b+(b+(a+b)+t1))))+(b+(b+(b+(b+(a+b)+t1)))+t4) < ((((w+t1)+((g+a))))+t4)+((((b+(a+b)+t1)))+b+t4))) : False := by
  omega


theorem d65 (a b g t1 t4 w : Nat)
  (h0 : ((b+(b+(b+(a+b)+t1)))+t4 < (((w+t1)+((g+a))))+(((b+(a+b)+t1)))))
  (h1 : (b < w+g))
  (h2 : (w < b))
  (h3 : (b ≤ t4))
  (h4 : (((b+(b+(b+(a+b)+t1))))+((((b+(a+b)+t1)))+b+t4) < ((((w+t1)+((g+a))))+t4)))
  (h5 : (b+(g+a) < w+(a+b))) : False := by
  omega


theorem d67 (a b g t1 t4 w : Nat)
  (h0 : (w < b))
  (h1 : (((b+(b+(b+(a+b)+t1))))+((((b+(a+b)+t1)))+b+t4) < ((((w+t1)+((g+a))))+t4)))
  (h2 : (b ≤ t4))
  (h3 : (b < w+g))
  (h4 : ((b+(b+(b+(a+b)+t1)))+t4 < (((w+t1)+((g+a))))+(((b+(a+b)+t1)))))
  (h5 : (b+(g+a) < w+(a+b))) : False := by
  omega


theorem d69 (a b g t1 t4 w : Nat)
  (h0 : (((w+t1)+((g+a))) < (b+(b+(a+b)+t1))))
  (h1 : (((((b+(a+b)+t1)))+b+t4) < ((((w+t1)+((g+a))))+t4))) : False := by
  omega


theorem d71 (a b g t1 t4 w : Nat)
  (h0 : (((w+t1)+((g+a))) < (b+(b+(a+b)+t1))))
  (h1 : (((((b+(a+b)+t1)))+b+t4) < ((((w+t1)+((g+a))))+t4))) : False := by
  omega


theorem d73 (a b g t1 w : Nat)
  (h0 : (((w+t1)+((g+a))) < (b+(b+(a+b)+t1))))
  (h1 : (b+(((b+(a+b)+t1))) < (((w+t1)+((g+a)))))) : False := by
  omega


theorem d75 (a b g t1 w : Nat)
  (h0 : (b+(((b+(a+b)+t1))) < (((w+t1)+((g+a))))))
  (h1 : (((w+t1)+((g+a))) < (b+(b+(a+b)+t1)))) : False := by
  omega


theorem d77 (a b g t1 w : Nat)
  (h0 : (w < b))
  (h1 : ((((b+(a+b)+t1))) < (((w+t1)+((g+a))))))
  (h2 : (b+(g+a) < w+(a+b))) : False := by
  omega


theorem d79 (a b g t1 w : Nat)
  (h0 : ((((b+(a+b)+t1)))+b < (((w+t1)+((g+a))))))
  (h1 : (((w+t1)+((g+a))) < (b+(b+(a+b)+t1)))) : False := by
  omega


theorem d82 (a b g t1 w : Nat)
  (h0 : (((w+t1)+((g+a))) < (b+(b+(a+b)+t1))))
  (h1 : ((((b+(a+b)+t1))+b) < (((w+t1)+((g+a)))) ∨ ((b+(b+(a+b)+t1)))+(b+(b+(b+(a+b)+t1))) < (((w+t1)+((g+a))))+(((b+(a+b)+t1))+b)))
  (h2 : ((((w+t1)+((g+a)))) < (b+(b+(b+(a+b)+t1))))) : False := by
  omega


theorem d84 (a b g t1 w : Nat)
  (h0 : ((((w+t1)+((g+a)))) < (b+(b+(b+(a+b)+t1)))))
  (h1 : ((((b+(a+b)+t1))+b) < (((w+t1)+((g+a)))) ∨ ((b+(b+(a+b)+t1)))+(b+(b+(b+(a+b)+t1))) < (((w+t1)+((g+a))))+(((b+(a+b)+t1))+b)))
  (h2 : (((w+t1)+((g+a))) < (b+(b+(a+b)+t1)))) : False := by
  omega


theorem d86 (a b g t1 w : Nat)
  (h0 : (b+(g+a) < w+(a+b)))
  (h1 : (((b+(b+(a+b)+t1)))+(((b+(a+b)+t1))+b) < (((w+t1)+((g+a))))))
  (h2 : (b < w+g))
  (h3 : ((b+(b+(b+(a+b)+t1))) < 2*(((w+t1)+((g+a))))))
  (h4 : (w < b)) : False := by
  omega


theorem d88 (a b g t1 w : Nat)
  (h0 : ((((b+(a+b)+t1))+b) < (((w+t1)+((g+a)))) ∨ ((b+(b+(a+b)+t1)))+(b+(b+(b+(a+b)+t1))) < (((w+t1)+((g+a))))+(((b+(a+b)+t1))+b)))
  (h1 : ((((w+t1)+((g+a)))) < (b+(b+(b+(a+b)+t1)))))
  (h2 : (((w+t1)+((g+a))) < (b+(b+(a+b)+t1)))) : False := by
  omega


theorem d90 (a b g t1 w : Nat)
  (h0 : ((b+(b+(b+(a+b)+t1))) < 2*(((w+t1)+((g+a))))))
  (h1 : (w < b))
  (h2 : (b+(g+a) < w+(a+b)))
  (h3 : (((b+(b+(a+b)+t1)))+(((b+(a+b)+t1))+b) < (((w+t1)+((g+a))))))
  (h4 : (b < w+g)) : False := by
  omega


theorem d92 (a b g t1 w : Nat)
  (h0 : (((w+t1)+((g+a))) < (b+(b+(a+b)+t1))))
  (h1 : ((((b+(a+b)+t1))+b) < (((w+t1)+((g+a)))) ∨ ((b+(b+(a+b)+t1)))+(b+(b+(b+(a+b)+t1))) < (((w+t1)+((g+a))))+(((b+(a+b)+t1))+b)))
  (h2 : ((((w+t1)+((g+a)))) < (b+(b+(b+(a+b)+t1))))) : False := by
  omega


theorem d94 (a b g t1 w : Nat)
  (h0 : (w < b))
  (h1 : (b < w+g))
  (h2 : ((b+(b+(b+(a+b)+t1))) < 2*(((w+t1)+((g+a))))))
  (h3 : (((b+(b+(a+b)+t1)))+(((b+(a+b)+t1))+b) < (((w+t1)+((g+a))))))
  (h4 : (b+(g+a) < w+(a+b))) : False := by
  omega


theorem d96 (a b g t1 w : Nat)
  (h0 : (b+(g+a) < w+(a+b)))
  (h1 : ((b+(b+(b+(a+b)+t1))) < 2*(((w+t1)+((g+a))))))
  (h2 : (((b+(b+(a+b)+t1)))+(((b+(a+b)+t1))+b) < (((w+t1)+((g+a))))))
  (h3 : (b < w+g))
  (h4 : (w < b)) : False := by
  omega


theorem d98 (a b g t1 w : Nat)
  (h0 : (((w+t1)+((g+a))) < (b+(b+(a+b)+t1))))
  (h1 : ((((b+(a+b)+t1))+b) < (((w+t1)+((g+a)))))) : False := by
  omega


theorem d100 (a b g t1 w : Nat)
  (h0 : ((((b+(a+b)+t1))+b) < (((w+t1)+((g+a))))))
  (h1 : (((w+t1)+((g+a))) < (b+(b+(a+b)+t1)))) : False := by
  omega


theorem d102 (a b g t1 w : Nat)
  (h0 : (((w+t1)+((g+a))) < (b+(b+(a+b)+t1))))
  (h1 : (b+((b+(a+b)+t1)) < ((w+t1)+((g+a))))) : False := by
  omega


theorem d104 (a b d g t1 t3 w : Nat)
  (h0 : ((b+(b+(a+b)+t1)) ≤ t3))
  (h1 : (0 < a))
  (h2 : ((a+b) ≤ t1))
  (h3 : (b+(g+a) < w+(a+b)))
  (h4 : (3*((w+t1)+((g+a)))+t3+2*((d+t1)) < 2*(b+(b+(b+(a+b)+t1))) ∨ 3*(((w+t1)+((g+a)))+t3) < 2*(b+(b+(a+b)+t1)) ∨ 3*(((w+t1)+((g+a)))+t3)+2*((d+t1)) < 2*(b+(b+(b+(a+b)+t1))+((b+(a+b)+t1)))))
  (h5 : (w < b))
  (h6 : (b < w+g)) : False := by
  omega


theorem d106 (a b g t1 w : Nat)
  (h0 : (b+((b+(a+b)+t1)) < ((w+t1)+((g+a)))))
  (h1 : (((w+t1)+((g+a))) < (b+(b+(a+b)+t1)))) : False := by
  omega


theorem d109 (a b d g t1 t3 w : Nat)
  (h0 : ((g+a) < w ∨ b+(a+b) < w+(g+a)))
  (h1 : ((b+(b+(a+b)+t1))+t3 < ((w+t1)+((g+a)))+((b+(a+b)+t1))))
  (h2 : (w < b))
  (h3 : (b+(g+a) < w+(a+b)))
  (h4 : (b < w+g))
  (h5 : (3*(w+t1)+((g+a))+2*(d+t1) < 2*(b+(b+(a+b)+t1)) ∨ 3*(w+t1)+((g+a)) < 2*(b+(a+b)+t1)))
  (h6 : (0 < a))
  (h7 : ((((b+(b+(a+b)+t1)))+(b+(b+(b+(a+b)+t1))+t3)) < 2*((((w+t1)+((g+a)))+t3)))) : False := by
  omega


theorem d111 (a b d g t1 t3 w : Nat)
  (h0 : (0 < a))
  (h1 : (b+(g+a) < w+(a+b)))
  (h2 : ((((b+(b+(a+b)+t1)))+(b+(b+(b+(a+b)+t1))+t3)) < 2*((((w+t1)+((g+a)))+t3))))
  (h3 : (w < b))
  (h4 : (3*(w+t1)+((g+a))+2*(d+t1) < 2*(b+(b+(a+b)+t1)) ∨ 3*(w+t1)+((g+a)) < 2*(b+(a+b)+t1)))
  (h5 : (b < w+g))
  (h6 : ((b+(b+(a+b)+t1))+t3 < ((w+t1)+((g+a)))+((b+(a+b)+t1))))
  (h7 : ((g+a) < w ∨ b+(a+b) < w+(g+a))) : False := by
  omega


theorem d113 (a b g t1 t3 w : Nat)
  (h0 : (b < w+g))
  (h1 : (0 < a))
  (h2 : (b+(g+a) < w+(a+b)))
  (h3 : ((a+b) ≤ t1))
  (h4 : (w < b))
  (h5 : (((b+(b+(a+b)+t1)))+(((b+(a+b)+t1))+b+t3) < (((w+t1)+((g+a)))+t3))) : False := by
  omega


theorem d115 (a b d g t1 t3 w : Nat)
  (h0 : (((w+t1)+((g+a))) < (b+(b+(a+b)+t1))))
  (h1 : (0 < a))
  (h2 : (3*(w+t1)+((g+a))+2*(d+t1) < 2*(b+(b+(a+b)+t1)) ∨ 3*(w+t1)+((g+a)) < 2*(b+(a+b)+t1)))
  (h3 : (b+(g+a) < w+(a+b)))
  (h4 : (b < w+g))
  (h5 : (w < b))
  (h6 : ((b+(b+(a+b)+t1))+t3 < ((w+t1)+((g+a)))+((b+(a+b)+t1))))
  (h7 : ((g+a) < w ∨ b+(a+b) < w+(g+a)))
  (h8 : ((((b+(a+b)+t1))+b+t3) < (((w+t1)+((g+a)))+t3) ∨ ((b+(b+(a+b)+t1)))+(b+(b+(b+(a+b)+t1))+t3) < (((w+t1)+((g+a)))+t3)+(((b+(a+b)+t1))+b+t3))) : False := by
  omega


theorem d117 (a b g t1 t3 w : Nat)
  (h0 : ((a+b) ≤ t1))
  (h1 : (b+(g+a) < w+(a+b)))
  (h2 : (w < b))
  (h3 : (0 < a))
  (h4 : (((b+(b+(a+b)+t1)))+(((b+(a+b)+t1))+b+t3) < (((w+t1)+((g+a)))+t3)))
  (h5 : (b < w+g)) : False := by
  omega


theorem d119 (a b g t1 t3 w : Nat)
  (h0 : ((a+b) ≤ t1))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : (0 < a))
  (h4 : (b+(g+a) < w+(a+b)))
  (h5 : (((b+(b+(a+b)+t1)))+(((b+(a+b)+t1))+b+t3) < (((w+t1)+((g+a)))+t3))) : False := by
  omega


theorem d121 (a b g t1 t3 w : Nat)
  (h0 : (((w+t1)+((g+a))) < (b+(b+(a+b)+t1))))
  (h1 : ((((b+(a+b)+t1))+b+t3) < (((w+t1)+((g+a)))+t3))) : False := by
  omega


theorem d123 (a b g t1 t3 w : Nat)
  (h0 : ((((b+(a+b)+t1))+b+t3) < (((w+t1)+((g+a)))+t3)))
  (h1 : (((w+t1)+((g+a))) < (b+(b+(a+b)+t1)))) : False := by
  omega


theorem d125 (a b g t1 w : Nat)
  (h0 : (b+((b+(a+b)+t1)) < ((w+t1)+((g+a)))))
  (h1 : (((w+t1)+((g+a))) < (b+(b+(a+b)+t1)))) : False := by
  omega


theorem d127 (a b g t1 w : Nat)
  (h0 : (b+((b+(a+b)+t1)) < ((w+t1)+((g+a)))))
  (h1 : (((w+t1)+((g+a))) < (b+(b+(a+b)+t1)))) : False := by
  omega


theorem d129 (a b g t1 w : Nat)
  (h0 : (((b+(a+b)+t1)) < ((w+t1)+((g+a)))))
  (h1 : (b+(g+a) < w+(a+b)))
  (h2 : (w < b)) : False := by
  omega


theorem d131 (a b g t1 w : Nat)
  (h0 : (((w+t1)+((g+a))) < (b+(b+(a+b)+t1))))
  (h1 : (((b+(a+b)+t1))+b < ((w+t1)+((g+a))))) : False := by
  omega


theorem d133 (a b g t1 w : Nat)
  (h0 : (b+(g+a) < w+(a+b)))
  (h1 : ((b+(a+b)+t1) < (w+t1)+((g+a))))
  (h2 : (w < b)) : False := by
  omega


theorem d135 (a b g t1 w : Nat)
  (h0 : ((b+(a+b)+t1) < (w+t1)+((g+a))))
  (h1 : (w < b))
  (h2 : (b+(g+a) < w+(a+b))) : False := by
  omega


theorem d137 (a b g w : Nat)
  (h0 : (0 < a))
  (h1 : (b+(g+a) < w))
  (h2 : (w < b))
  (h3 : (b < w+g)) : False := by
  omega


theorem d139 (a b g t1 w : Nat)
  (h0 : (b+(g+a) < w+(a+b)))
  (h1 : ((a+b)+t1 < w+(g+a)))
  (h2 : (w < b))
  (h3 : (b ≤ t1)) : False := by
  omega


theorem d141 (a b g w : Nat)
  (h0 : (w < b))
  (h1 : (b+(g+a) < w))
  (h2 : (0 < a))
  (h3 : (b < w+g)) : False := by
  omega


theorem d143 (a b g w : Nat)
  (h0 : (b+(g+a) < w))
  (h1 : (0 < a))
  (h2 : (b < w+g))
  (h3 : (w < b)) : False := by
  omega


theorem d147 (a b g w : Nat)
  (h0 : ((g+a) < w))
  (h1 : (0 < a))
  (h2 : (w < b))
  (h3 : ((((a+b))+(b+(a+b)+b)) < ((w+(g+a)+b))+b)) : False := by
  omega


theorem d149 (a b g w : Nat)
  (h0 : (w < b))
  (h1 : ((g+a) < w))
  (h2 : ((((a+b))+(b+(a+b)+b)) < ((w+(g+a)+b))+b))
  (h3 : (0 < a)) : False := by
  omega


theorem d151 (a b d g w : Nat)
  (h0 : ((g+a) < w))
  (h1 : (3*w+b+(g+a)+2*d < 2*(b+(a+b)) ∨ 3*(w+b)+(g+a) < 2*(a+b)))
  (h2 : (w < b))
  (h3 : (0 < a))
  (h4 : (((((a+b)))+(((a+b))+(b+(a+b)+b))) < 2*(((w+(g+a)+b))))) : False := by
  omega


theorem d153 (a b g w : Nat)
  (h0 : ((g+a) < w))
  (h1 : ((((a+b))+(b+(a+b)+b)) < ((w+(g+a)+b))+b))
  (h2 : (w < b))
  (h3 : (0 < a)) : False := by
  omega


theorem d155 (a b d g t3 w : Nat)
  (h0 : (3*((w+(g+a)+b))+t3+2*((d+b)) < 2*((((a+b)))+(((a+b))+(b+(a+b)+b))) ∨ 3*(((w+(g+a)+b))+t3) < 2*(((a+b))+(b+(a+b)+b)) ∨ 3*(((w+(g+a)+b))+t3)+2*((d+b)) < 2*((((a+b)))+(((a+b))+(b+(a+b)+b))+b)))
  (h1 : (0 < a))
  (h2 : ((((a+b))+(b+(a+b)+b)) ≤ t3))
  (h3 : (w < b))
  (h4 : (b < w+g))
  (h5 : ((g+a) < w)) : False := by
  omega


theorem d157 (a b g w : Nat)
  (h0 : ((g+a) < w))
  (h1 : (0 < a))
  (h2 : ((((a+b))+(b+(a+b)+b)) < ((w+(g+a)+b))+b))
  (h3 : (w < b)) : False := by
  omega


theorem d160 (a b d g t3 w : Nat)
  (h0 : ((g+a) < w))
  (h1 : (w < b))
  (h2 : (0 < a))
  (h3 : (b < w+g))
  (h4 : (3*((w+(g+a)+b))+t3+2*((d+b)) < 2*((((a+b)))+(((a+b))+(b+(a+b)+b))) ∨ 3*(((w+(g+a)+b))+t3) < 2*(((a+b))+(b+(a+b)+b)) ∨ 3*(((w+(g+a)+b))+t3)+2*((d+b)) < 2*((((a+b)))+(((a+b))+(b+(a+b)+b))+b)))
  (h5 : ((((((a+b))+(b+(a+b)+b)))+((((a+b)))+(((a+b))+(b+(a+b)+b))+t3)) < 2*((((w+(g+a)+b))+t3)))) : False := by
  omega


theorem d162 (a b d g t3 w : Nat)
  (h0 : (3*((w+(g+a)+b))+t3+2*((d+b)) < 2*((((a+b)))+(((a+b))+(b+(a+b)+b))) ∨ 3*(((w+(g+a)+b))+t3) < 2*(((a+b))+(b+(a+b)+b)) ∨ 3*(((w+(g+a)+b))+t3)+2*((d+b)) < 2*((((a+b)))+(((a+b))+(b+(a+b)+b))+b)))
  (h1 : (w < b))
  (h2 : ((g+a) < w))
  (h3 : (0 < a))
  (h4 : (b < w+g))
  (h5 : ((((((a+b))+(b+(a+b)+b)))+((((a+b)))+(((a+b))+(b+(a+b)+b))+t3)) < 2*((((w+(g+a)+b))+t3)))) : False := by
  omega


theorem d164 (a b g t3 t4 w : Nat)
  (h0 : (0 < a))
  (h1 : (b < w+g))
  (h2 : (((((a+b)))+(((a+b))+(b+(a+b)+b))+t3) ≤ t4))
  (h3 : ((g+a) < w))
  (h4 : (w < b))
  (h5 : (((((a+b))+(b+(a+b)+b)))+t4 < (((w+(g+a)+b))+t3)+b)) : False := by
  omega


theorem d166 (a b d g t3 w : Nat)
  (h0 : (3*(((w+(g+a)+b))+t3)+((((a+b)))+(((a+b))+(b+(a+b)+b))+t3)+b+2*(((d+b))+t3) < 2*(((((a+b))+(b+(a+b)+b)))+((((a+b)))+(((a+b))+(b+(a+b)+b))+t3)) ∨ 3*((((w+(g+a)+b))+t3)+((((a+b)))+(((a+b))+(b+(a+b)+b))+t3))+b < 2*((((a+b)))+(((a+b))+(b+(a+b)+b))+t3)))
  (h1 : ((((a+b))) ≤ t3))
  (h2 : (b < w+g)) : False := by
  omega


end Five.Cuts.Elems
