module

public import FiveThirds.Cuts

@[expose] public section

namespace Five.Cuts
set_option maxHeartbeats 20000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
private theorem validOf {n : Nat} {m : Mode} {x : State} (t : Walk n m x) : Valid x := by
  cases n with
  | zero => exact t
  | succ n => exact t.1
private theorem d4 (a b g w : Nat)
  (h0 : ((w+g+a) < (a+b+a)))
  (h1 : (g < w))
  (h2 : (w < b))
  (h3 : (0 < a))
  (h4 : ((((a+b+a))+(b+(a+b+a))) < 2*(((w+g+a))))) : False := by
  omega

private theorem d6 (a b g w : Nat)
  (h0 : (g < w))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : (0 < a))
  (h3 : ((((a+b+a))+(b+(a+b+a))) < 2*(((w+g+a)))))
  (h4 : (w < b)) : False := by
  omega

private theorem d8 (a b g w : Nat)
  (h0 : (w < b))
  (h1 : (0 < a))
  (h2 : (g < w))
  (h3 : (((a+b+a))+(a+b) < ((w+g+a)))) : False := by
  omega

private theorem d11 (a b g t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (g < w))
  (h3 : ((((a+b+a))+(b+(a+b+a))+t2) < (((w+g+a))+t2)+((a+b)))) : False := by
  omega

private theorem d13 (a b g t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (g < w))
  (h3 : ((((a+b+a))+(b+(a+b+a))+t2) < (((w+g+a))+t2)+((a+b)))) : False := by
  omega

private theorem d16 (a b g t2 w : Nat)
  (h0 : (g < w))
  (h1 : (0 < a))
  (h2 : (((((a+b+a))+(b+(a+b+a))+t2)) < ((((w+g+a))+t2))+(((a+b)))))
  (h3 : (w < b)) : False := by
  omega

private theorem d18 (a b g t2 w : Nat)
  (h0 : (g < w))
  (h1 : (0 < a))
  (h2 : (((((a+b+a))+(b+(a+b+a))+t2)) < ((((w+g+a))+t2))+(((a+b)))))
  (h3 : (w < b)) : False := by
  omega

private theorem d20 (a b g t2 w : Nat)
  (h0 : (g < w))
  (h1 : (0 < a))
  (h2 : (((((a+b+a))+(b+(a+b+a))+t2)) < ((((w+g+a))+t2))+(((a+b)))))
  (h3 : (w < b)) : False := by
  omega

private theorem d22 (a b g t2 w : Nat)
  (h0 : (((((a+b+a))+(b+(a+b+a))+t2)) < ((((w+g+a))+t2))+(((a+b)))))
  (h1 : (g < w))
  (h2 : (0 < a))
  (h3 : (w < b)) : False := by
  omega

private theorem d24 (a b g t2 w : Nat)
  (h0 : (g < w))
  (h1 : (((((a+b+a))+(b+(a+b+a))+t2)) < ((((w+g+a))+t2))+(((a+b)))))
  (h2 : (0 < a))
  (h3 : (w < b)) : False := by
  omega

private theorem d26 (a b g t2 w : Nat)
  (h0 : (w < b))
  (h1 : (g < w))
  (h2 : (((((a+b+a))+(b+(a+b+a))+t2)) < ((((w+g+a))+t2))+(((a+b)))))
  (h3 : (0 < a)) : False := by
  omega

private theorem d14 (a b d g t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (g < w))
  (tree : Walk 3 .ban ⟨((((a+b+a))+(b+(a+b+a))+t2)), ((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)), ((((d+a))+t2)), ((((w+g+a))+t2)), (((a+b))), .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨t4,_,_,c2,_,_,_,t⟩ |
    ⟨t4,_,_,c2,_,_,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d16 a b g t2 w h2 h0 c0 h1
  · exact d18 a b g t2 w h2 h0 c0 h1
  · exact d20 a b g t2 w h2 h0 c2 h1
  · exact d22 a b g t2 w c2 h2 h0 h1
  · exact d24 a b g t2 w h2 c0 h0 h1
  · exact d26 a b g t2 w h1 h2 c0 h0

private theorem d28 (a b g t2 w : Nat)
  (h0 : (w < b))
  (h1 : (g < w))
  (h2 : (0 < a))
  (h3 : ((((a+b+a))+(b+(a+b+a))+t2) < (((w+g+a))+t2)+((a+b)))) : False := by
  omega

private theorem d30 (a b d g t2 t3 w : Nat)
  (h0 : (w < b))
  (h1 : ((((a+b+a))+(b+(a+b+a))+t2) ≤ t3))
  (h2 : (3*(((w+g+a))+t2)+t3+2*(((d+a))+t2) < 2*((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)) ∨ 3*((((w+g+a))+t2)+t3) < 2*(((a+b+a))+(b+(a+b+a))+t2) ∨ 3*((((w+g+a))+t2)+t3)+2*(((d+a))+t2) < 2*((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)+((a+b)))))
  (h3 : (b < w+g))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : (0 < a))
  (h6 : (g < w))
  (h7 : ((b+(a+b+a)) ≤ t2)) : False := by
  omega

private theorem d32 (a b g t2 w : Nat)
  (h0 : ((((a+b+a))+(b+(a+b+a))+t2) < (((w+g+a))+t2)+((a+b))))
  (h1 : (w < b))
  (h2 : (g < w))
  (h3 : (0 < a)) : False := by
  omega

private theorem d34 (a b d g t2 t3 w : Nat)
  (h0 : (b < w+g))
  (h1 : (0 < a))
  (h2 : ((w+g+a) < (a+b+a)))
  (h3 : (w < b))
  (h4 : ((b+(a+b+a)) ≤ t2))
  (h5 : (g < w))
  (h6 : ((((a+b+a))) ≤ t3))
  (h7 : (3*(((w+g+a))+t2)+t3+2*(((d+a))+t2) < 2*((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)) ∨ 3*((((w+g+a))+t2)+t3) < 2*(((a+b+a))+(b+(a+b+a))+t2) ∨ 3*((((w+g+a))+t2)+t3)+2*(((d+a))+t2) < 2*((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)+((a+b))))) : False := by
  omega

private theorem d38 (a b d g t2 w : Nat)
  (h0 : ((w+g+a) < (a+b+a)))
  (h1 : (g < w))
  (h2 : (3*(((w+g+a))+t2)+((a+b))+2*(((d+a))+t2) < 2*((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)) ∨ 3*(((w+g+a))+t2)+((a+b)) < 2*(((a+b+a))+(b+(a+b+a))+t2)))
  (h3 : (w < b))
  (h4 : (0 < a))
  (h5 : (b < w+g))
  (h6 : (((((((a+b+a)))))+(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))) < 2*((((((w+g+a))+t2)+((a+b))))))) : False := by
  omega

private theorem d40 (a b d g t2 w : Nat)
  (h0 : (3*(((w+g+a))+t2)+((a+b))+2*(((d+a))+t2) < 2*((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)) ∨ 3*(((w+g+a))+t2)+((a+b)) < 2*(((a+b+a))+(b+(a+b+a))+t2)))
  (h1 : (g < w))
  (h2 : (w < b))
  (h3 : (0 < a))
  (h4 : (b < w+g))
  (h5 : (((((((a+b+a)))))+(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))) < 2*((((((w+g+a))+t2)+((a+b)))))))
  (h6 : ((w+g+a) < (a+b+a))) : False := by
  omega

private theorem d42 (a b g t2 w : Nat)
  (h0 : ((((((a+b+a)))))+(((((a+b+a))+(b+(a+b+a))+t2))) < (((((w+g+a))+t2)+((a+b))))))
  (h1 : (((((w+g+a))+t2)+((a+b))) < ((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))) : False := by
  omega

private theorem d44 (a b d g t2 t5 w : Nat)
  (h0 : (3*(((((w+g+a))+t2)+((a+b))))+t5+2*(((((d+a))+t2))) < 2*((((((a+b+a)))))+(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))) ∨ 3*((((((w+g+a))+t2)+((a+b))))+t5) < 2*(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))) ∨ 3*((((((w+g+a))+t2)+((a+b))))+t5)+2*(((((d+a))+t2))) < 2*((((((a+b+a)))))+(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a))+(b+(a+b+a))+t2))))))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : ((b+(a+b+a)) ≤ t2))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : (g < w))
  (h6 : ((((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))) ≤ t5)) : False := by
  omega

private theorem d46 (a b g t2 w : Nat)
  (h0 : ((((((a+b+a)))))+(((((a+b+a))+(b+(a+b+a))+t2))) < (((((w+g+a))+t2)+((a+b))))))
  (h1 : (((((w+g+a))+t2)+((a+b))) < ((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))) : False := by
  omega

private theorem d49 (a b d g t2 t5 w : Nat)
  (h0 : ((w+g+a) < (a+b+a)))
  (h1 : (w < b))
  (h2 : (0 < a))
  (h3 : (b < w+g))
  (h4 : (3*(((((w+g+a))+t2)+((a+b))))+t5+2*(((((d+a))+t2))) < 2*((((((a+b+a)))))+(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))) ∨ 3*((((((w+g+a))+t2)+((a+b))))+t5) < 2*(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))) ∨ 3*((((((w+g+a))+t2)+((a+b))))+t5)+2*(((((d+a))+t2))) < 2*((((((a+b+a)))))+(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a))+(b+(a+b+a))+t2))))))
  (h5 : (g < w))
  (h6 : ((((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+t5 < (((((w+g+a))+t2)+((a+b))))+(((((a+b+a))+(b+(a+b+a))+t2)))))
  (h7 : ((((((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))))+((((((a+b+a)))))+(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+t5)) < 2*(((((((w+g+a))+t2)+((a+b))))+t5)))) : False := by
  omega

private theorem d51 (a b d g t2 t5 w : Nat)
  (h0 : ((((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+t5 < (((((w+g+a))+t2)+((a+b))))+(((((a+b+a))+(b+(a+b+a))+t2)))))
  (h1 : (0 < a))
  (h2 : (w < b))
  (h3 : (g < w))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : ((((((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))))+((((((a+b+a)))))+(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+t5)) < 2*(((((((w+g+a))+t2)+((a+b))))+t5))))
  (h6 : (3*(((((w+g+a))+t2)+((a+b))))+t5+2*(((((d+a))+t2))) < 2*((((((a+b+a)))))+(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))) ∨ 3*((((((w+g+a))+t2)+((a+b))))+t5) < 2*(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))) ∨ 3*((((((w+g+a))+t2)+((a+b))))+t5)+2*(((((d+a))+t2))) < 2*((((((a+b+a)))))+(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a))+(b+(a+b+a))+t2))))))
  (h7 : (b < w+g)) : False := by
  omega

private theorem d53 (a b g t2 t5 w : Nat)
  (h0 : (0 < a))
  (h1 : (g < w))
  (h2 : (((((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))))+((((((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a)))))+t5) < ((((((w+g+a))+t2)+((a+b))))+t5)))
  (h3 : ((((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+t5 < (((((w+g+a))+t2)+((a+b))))+(((((a+b+a))+(b+(a+b+a))+t2)))))
  (h4 : (w < b))
  (h5 : ((((((a+b+a))))) ≤ t5))
  (h6 : (b < w+g)) : False := by
  omega

private theorem d55 (a b d g t2 t5 w : Nat)
  (h0 : (((((w+g+a))+t2)+((a+b))) < ((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))))
  (h1 : (3*(((w+g+a))+t2)+((a+b))+2*(((d+a))+t2) < 2*((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)) ∨ 3*(((w+g+a))+t2)+((a+b)) < 2*(((a+b+a))+(b+(a+b+a))+t2)))
  (h2 : ((w+g+a) < (a+b+a)))
  (h3 : ((((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+t5 < (((((w+g+a))+t2)+((a+b))))+(((((a+b+a))+(b+(a+b+a))+t2)))))
  (h4 : (w < b))
  (h5 : (g < w))
  (h6 : (b < w+g))
  (h7 : (((((((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a)))))+t5) < ((((((w+g+a))+t2)+((a+b))))+t5) ∨ ((((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))))+((((((a+b+a)))))+(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+t5) < ((((((w+g+a))+t2)+((a+b))))+t5)+((((((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a)))))+t5))) : False := by
  omega

private theorem d57 (a b g t2 t5 w : Nat)
  (h0 : ((((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+t5 < (((((w+g+a))+t2)+((a+b))))+(((((a+b+a))+(b+(a+b+a))+t2)))))
  (h1 : ((((((a+b+a))))) ≤ t5))
  (h2 : (0 < a))
  (h3 : (g < w))
  (h4 : (((((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))))+((((((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a)))))+t5) < ((((((w+g+a))+t2)+((a+b))))+t5)))
  (h5 : (w < b))
  (h6 : (b < w+g)) : False := by
  omega

private theorem d59 (a b g t2 t5 w : Nat)
  (h0 : (((((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))))+((((((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a)))))+t5) < ((((((w+g+a))+t2)+((a+b))))+t5)))
  (h1 : ((b+(a+b+a)) ≤ t2))
  (h2 : (b < w+g))
  (h3 : ((w+g+a) < (a+b+a)))
  (h4 : (w < b))
  (h5 : (g < w)) : False := by
  omega

private theorem d61 (a b g t2 t5 w : Nat)
  (h0 : (((((((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a)))))+t5) < ((((((w+g+a))+t2)+((a+b))))+t5)))
  (h1 : (((((w+g+a))+t2)+((a+b))) < ((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))) : False := by
  omega

private theorem d63 (a b g t2 t5 w : Nat)
  (h0 : (((((((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a)))))+t5) < ((((((w+g+a))+t2)+((a+b))))+t5)))
  (h1 : (((((w+g+a))+t2)+((a+b))) < ((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))) : False := by
  omega

private theorem d47 (a b d g t2 t5 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : (g < w))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : ((b+(a+b+a)) ≤ t2))
  (h6 : (3*(((w+g+a))+t2)+((a+b))+2*(((d+a))+t2) < 2*((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)) ∨ 3*(((w+g+a))+t2)+((a+b)) < 2*(((a+b+a))+(b+(a+b+a))+t2)))
  (h7 : (((((w+g+a))+t2)+((a+b))) < ((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))))
  (h8 : ((((((a+b+a))))) ≤ t5))
  (h9 : (3*(((((w+g+a))+t2)+((a+b))))+t5+2*(((((d+a))+t2))) < 2*((((((a+b+a)))))+(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))) ∨ 3*((((((w+g+a))+t2)+((a+b))))+t5) < 2*(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))) ∨ 3*((((((w+g+a))+t2)+((a+b))))+t5)+2*(((((d+a))+t2))) < 2*((((((a+b+a)))))+(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a))+(b+(a+b+a))+t2))))))
  (h10 : ((((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+t5 < (((((w+g+a))+t2)+((a+b))))+(((((a+b+a))+(b+(a+b+a))+t2)))))
  (tree : Walk 1 .banL ⟨((((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))), ((((((a+b+a)))))+(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+t5), ((((((d+a))+t2)))+t5), ((((((w+g+a))+t2)+((a+b))))+t5), ((((((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a)))))+t5), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t6,_,_,_,_,c4,t⟩ |
    ⟨t6,f6,_,_,c2,_,_,_,t⟩ |
    ⟨t6,_,_,_,_,_,_,t⟩ |
    ⟨t6,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨(((((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))))), (((((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))))+((((((a+b+a)))))+(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+t5)), (((((((d+a))+t2)))+t5)), (((((((w+g+a))+t2)+((a+b))))+t5)), (((((((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a)))))+t5)), .long⟩ := validOf (m := .ban) (n := 0) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d49 a b d g t2 t5 w h4 h1 h0 h2 h9 h3 h10 u4
  · have hh : Valid ⟨(((((((a+b+a)))))+(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+t5)), (((((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))))+((((((a+b+a)))))+(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+t5)), (((((((d+a))+t2)))+t5)), (((((((w+g+a))+t2)+((a+b))))+t5)), (((((((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a)))))+t5)+((((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))))), .long⟩ := validOf (m := .ban) (n := 0) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d51 a b d g t2 t5 w h10 h0 h1 h3 h4 u4 h9 h2
  · exact d53 a b g t2 t5 w h0 h3 c0 h10 h1 h8 h2
  · exact d55 a b d g t2 t5 w h7 h6 h4 h10 h1 h3 h2 c4
  · exact d57 a b g t2 t5 w h10 h8 h0 h3 c2 h1 h2
  · exact t
  · exact t
  · exact d59 a b g t2 t5 w c0 h5 h2 h4 h1 h3
  · exact d61 a b g t2 t5 w c1 h7
  · exact d63 a b g t2 t5 w c1 h7

private theorem d65 (a b g t2 w : Nat)
  (h0 : ((((((a+b+a)))))+(((((a+b+a))+(b+(a+b+a))+t2))) < (((((w+g+a))+t2)+((a+b))))))
  (h1 : (((((w+g+a))+t2)+((a+b))) < ((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))) : False := by
  omega

private theorem d67 (a b g t2 w : Nat)
  (h0 : (((((w+g+a))+t2)+((a+b))) < ((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))))
  (h1 : ((((((a+b+a)))))+(((((a+b+a))+(b+(a+b+a))+t2))) < (((((w+g+a))+t2)+((a+b)))))) : False := by
  omega

private theorem d69 (a b g t2 w : Nat)
  (h0 : (g < w))
  (h1 : ((((((a+b+a))+(b+(a+b+a))+t2))) < (((((w+g+a))+t2)+((a+b))))))
  (h2 : (w < b))
  (h3 : (0 < a)) : False := by
  omega

private theorem d71 (a b g t2 w : Nat)
  (h0 : (((((w+g+a))+t2)+((a+b))) < ((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))))
  (h1 : ((((((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a))))) < (((((w+g+a))+t2)+((a+b)))))) : False := by
  omega

private theorem d36 (a b d g t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : (g < w))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : ((b+(a+b+a)) ≤ t2))
  (h6 : (3*(((w+g+a))+t2)+((a+b))+2*(((d+a))+t2) < 2*((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)) ∨ 3*(((w+g+a))+t2)+((a+b)) < 2*(((a+b+a))+(b+(a+b+a))+t2)))
  (h7 : (((((w+g+a))+t2)+((a+b))) < ((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))))
  (tree : Walk 2 .ban ⟨(((((a+b+a))))), (((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))), (((((d+a))+t2))), (((((w+g+a))+t2)+((a+b)))), (((((a+b+a))+(b+(a+b+a))+t2))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t5,c0,c1,_,_,_,t⟩ |
    ⟨t5,f5,_,_,c2,_,_,_,t⟩ |
    ⟨t5,c0,c1,_,_,_,c5,t⟩ |
    ⟨t5,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · have hh : Valid ⟨((((((a+b+a)))))), ((((((a+b+a)))))+(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))), ((((((d+a))+t2)))), ((((((w+g+a))+t2)+((a+b))))), ((((((a+b+a))+(b+(a+b+a))+t2)))), .long⟩ := validOf (m := .ban) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d38 a b d g t2 w h4 h3 h6 h1 h0 h2 u4
  · have hh : Valid ⟨((((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))), ((((((a+b+a)))))+(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))), ((((((d+a))+t2)))), ((((((w+g+a))+t2)+((a+b))))), ((((((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a)))))), .long⟩ := validOf (m := .ban) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d40 a b d g t2 w h6 h3 h1 h0 h2 u4 h4
  · exact d42 a b g t2 w c0 h7
  · exact d44 a b d g t2 t5 w c1 h1 h2 h5 h4 h3 c0
  · exact d46 a b g t2 w c2 h7
  · exact d47 a b d g t2 t5 w h0 h1 h2 h3 h4 h5 h6 h7 c0 c1 c5 t
  · exact d65 a b g t2 w c2 h7
  · exact d67 a b g t2 w h7 c0
  · exact d69 a b g t2 w h3 c1 h1 h0
  · exact d71 a b g t2 w h7 c4

private theorem d74 (a b g t2 w : Nat)
  (h0 : ((((((a+b+a))+(b+(a+b+a))+t2))+((((a+b+a))))) < (((((w+g+a))+t2)+((a+b)))) ∨ (((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))) < (((((w+g+a))+t2)+((a+b))))+(((((a+b+a))+(b+(a+b+a))+t2))+((((a+b+a)))))))
  (h1 : ((((((w+g+a))+t2)+((a+b)))) < (((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))))
  (h2 : (((((w+g+a))+t2)+((a+b))) < ((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))) : False := by
  omega

private theorem d76 (a b g t2 w : Nat)
  (h0 : (((((w+g+a))+t2)+((a+b))) < ((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))))
  (h1 : ((((((w+g+a))+t2)+((a+b)))) < (((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))))
  (h2 : ((((((a+b+a))+(b+(a+b+a))+t2))+((((a+b+a))))) < (((((w+g+a))+t2)+((a+b)))) ∨ (((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))) < (((((w+g+a))+t2)+((a+b))))+(((((a+b+a))+(b+(a+b+a))+t2))+((((a+b+a))))))) : False := by
  omega

private theorem d78 (a b g t2 w : Nat)
  (h0 : (b < w+g))
  (h1 : (g < w))
  (h2 : (w < b))
  (h3 : ((((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))) < 2*(((((w+g+a))+t2)+((a+b))))))
  (h4 : (0 < a))
  (h5 : ((((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a))+(b+(a+b+a))+t2))+((((a+b+a))))) < (((((w+g+a))+t2)+((a+b)))))) : False := by
  omega

private theorem d80 (a b g t2 w : Nat)
  (h0 : (((((w+g+a))+t2)+((a+b))) < ((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))))
  (h1 : ((((((a+b+a))+(b+(a+b+a))+t2))+((((a+b+a))))) < (((((w+g+a))+t2)+((a+b)))) ∨ (((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))) < (((((w+g+a))+t2)+((a+b))))+(((((a+b+a))+(b+(a+b+a))+t2))+((((a+b+a)))))))
  (h2 : ((((((w+g+a))+t2)+((a+b)))) < (((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))))) : False := by
  omega

private theorem d82 (a b g t2 w : Nat)
  (h0 : ((((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a))+(b+(a+b+a))+t2))+((((a+b+a))))) < (((((w+g+a))+t2)+((a+b))))))
  (h1 : (0 < a))
  (h2 : (b < w+g))
  (h3 : (w < b))
  (h4 : ((((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))) < 2*(((((w+g+a))+t2)+((a+b))))))
  (h5 : (g < w)) : False := by
  omega

private theorem d84 (a b g t2 w : Nat)
  (h0 : ((((((w+g+a))+t2)+((a+b)))) < (((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))))
  (h1 : (((((w+g+a))+t2)+((a+b))) < ((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))))
  (h2 : ((((((a+b+a))+(b+(a+b+a))+t2))+((((a+b+a))))) < (((((w+g+a))+t2)+((a+b)))) ∨ (((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))) < (((((w+g+a))+t2)+((a+b))))+(((((a+b+a))+(b+(a+b+a))+t2))+((((a+b+a))))))) : False := by
  omega

private theorem d86 (a b g t2 w : Nat)
  (h0 : (w < b))
  (h1 : ((((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a))+(b+(a+b+a))+t2))+((((a+b+a))))) < (((((w+g+a))+t2)+((a+b))))))
  (h2 : (g < w))
  (h3 : (b < w+g))
  (h4 : (0 < a))
  (h5 : ((((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))) < 2*(((((w+g+a))+t2)+((a+b)))))) : False := by
  omega

private theorem d88 (a b g t2 w : Nat)
  (h0 : ((((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a))+(b+(a+b+a))+t2))+((((a+b+a))))) < (((((w+g+a))+t2)+((a+b))))))
  (h1 : (w < b))
  (h2 : (g < w))
  (h3 : (0 < a))
  (h4 : ((((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))) < 2*(((((w+g+a))+t2)+((a+b))))))
  (h5 : (b < w+g)) : False := by
  omega

private theorem d90 (a b g t2 w : Nat)
  (h0 : ((((((a+b+a))+(b+(a+b+a))+t2))+((((a+b+a))))) < (((((w+g+a))+t2)+((a+b))))))
  (h1 : (((((w+g+a))+t2)+((a+b))) < ((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))) : False := by
  omega

private theorem d92 (a b g t2 w : Nat)
  (h0 : ((((((a+b+a))+(b+(a+b+a))+t2))+((((a+b+a))))) < (((((w+g+a))+t2)+((a+b))))))
  (h1 : (((((w+g+a))+t2)+((a+b))) < ((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))) : False := by
  omega

private theorem d72 (a b d g t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : (g < w))
  (h4 : (((((w+g+a))+t2)+((a+b))) < ((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))))
  (tree : Walk 2 .ban ⟨(((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))), (((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))), (((((d+a))+t2))), (((((w+g+a))+t2)+((a+b)))), (((((a+b+a))+(b+(a+b+a))+t2))+((((a+b+a))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,v4,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t5,_,_,_,_,c4,t⟩ |
    ⟨t5,f5,_,_,c2,_,_,_,t⟩ |
    ⟨t5,_,_,_,_,c4,_,t⟩ |
    ⟨t5,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d74 a b g t2 w c2 v3 h4
  · exact d76 a b g t2 w h4 v3 c2
  · exact d78 a b g t2 w h2 h3 h1 v4 h0 c0
  · exact d80 a b g t2 w h4 c4 v3
  · exact d82 a b g t2 w c2 h0 h2 h1 v4 h3
  · exact d84 a b g t2 w v3 h4 c4
  · exact d86 a b g t2 w h1 c2 h3 h2 h0 v4
  · exact d88 a b g t2 w c0 h1 h3 h0 v4 h2
  · exact d90 a b g t2 w c1 h4
  · exact d92 a b g t2 w c1 h4

private theorem d94 (a b g t2 w : Nat)
  (h0 : (((((w+g+a))+t2)+((a+b))) < ((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))))
  (h1 : (((((a+b+a))))+((((a+b+a))+(b+(a+b+a))+t2)) < ((((w+g+a))+t2)+((a+b))))) : False := by
  omega

private theorem d96 (a b d g t2 t4 w : Nat)
  (h0 : (g < w))
  (h1 : (b < w+g))
  (h2 : (3*((((w+g+a))+t2)+((a+b)))+t4+2*((((d+a))+t2)) < 2*(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2)+((a+b)))+t4) < 2*((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)) ∨ 3*(((((w+g+a))+t2)+((a+b)))+t4)+2*((((d+a))+t2)) < 2*(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))+((((a+b+a))+(b+(a+b+a))+t2)))))
  (h3 : ((b+(a+b+a)) ≤ t2))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : (w < b))
  (h6 : (((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)) ≤ t4))
  (h7 : (0 < a)) : False := by
  omega

private theorem d98 (a b g t2 w : Nat)
  (h0 : (((((a+b+a))))+((((a+b+a))+(b+(a+b+a))+t2)) < ((((w+g+a))+t2)+((a+b)))))
  (h1 : (((((w+g+a))+t2)+((a+b))) < ((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))) : False := by
  omega

private theorem d101 (a b d g t2 t4 w : Nat)
  (h0 : (b < w+g))
  (h1 : (w < b))
  (h2 : (g < w))
  (h3 : (3*(((w+g+a))+t2)+((a+b))+2*(((d+a))+t2) < 2*((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)) ∨ 3*(((w+g+a))+t2)+((a+b)) < 2*(((a+b+a))+(b+(a+b+a))+t2)))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : (((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))+t4 < ((((w+g+a))+t2)+((a+b)))+((((a+b+a))+(b+(a+b+a))+t2))))
  (h6 : (((((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))+t4)) < 2*((((((w+g+a))+t2)+((a+b)))+t4)))) : False := by
  omega

private theorem d103 (a b d g t2 t4 w : Nat)
  (h0 : (((((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))+t4)) < 2*((((((w+g+a))+t2)+((a+b)))+t4))))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : ((w+g+a) < (a+b+a)))
  (h4 : (3*(((w+g+a))+t2)+((a+b))+2*(((d+a))+t2) < 2*((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)) ∨ 3*(((w+g+a))+t2)+((a+b)) < 2*(((a+b+a))+(b+(a+b+a))+t2)))
  (h5 : (g < w))
  (h6 : (((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))+t4 < ((((w+g+a))+t2)+((a+b)))+((((a+b+a))+(b+(a+b+a))+t2)))) : False := by
  omega

private theorem d105 (a b g t2 t4 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : ((((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a))+(b+(a+b+a))+t2))+((((a+b+a))))+t4) < (((((w+g+a))+t2)+((a+b)))+t4)))
  (h3 : (g < w))
  (h4 : ((b+(a+b+a)) ≤ t2))
  (h5 : (b < w+g)) : False := by
  omega

private theorem d107 (a b d g t2 t4 w : Nat)
  (h0 : (b < w+g))
  (h1 : (((((w+g+a))+t2)+((a+b))) < ((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))))
  (h2 : (w < b))
  (h3 : ((w+g+a) < (a+b+a)))
  (h4 : (((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))+t4 < ((((w+g+a))+t2)+((a+b)))+((((a+b+a))+(b+(a+b+a))+t2))))
  (h5 : (3*(((w+g+a))+t2)+((a+b))+2*(((d+a))+t2) < 2*((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)) ∨ 3*(((w+g+a))+t2)+((a+b)) < 2*(((a+b+a))+(b+(a+b+a))+t2)))
  (h6 : (g < w))
  (h7 : ((((((a+b+a))+(b+(a+b+a))+t2))+((((a+b+a))))+t4) < (((((w+g+a))+t2)+((a+b)))+t4) ∨ (((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))+t4) < (((((w+g+a))+t2)+((a+b)))+t4)+(((((a+b+a))+(b+(a+b+a))+t2))+((((a+b+a))))+t4))) : False := by
  omega

private theorem d109 (a b g t2 t4 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : ((((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a))+(b+(a+b+a))+t2))+((((a+b+a))))+t4) < (((((w+g+a))+t2)+((a+b)))+t4)))
  (h4 : (g < w))
  (h5 : ((b+(a+b+a)) ≤ t2)) : False := by
  omega

private theorem d111 (a b g t2 t4 w : Nat)
  (h0 : ((b+(a+b+a)) ≤ t2))
  (h1 : (w < b))
  (h2 : (g < w))
  (h3 : ((((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a))+(b+(a+b+a))+t2))+((((a+b+a))))+t4) < (((((w+g+a))+t2)+((a+b)))+t4)))
  (h4 : (b < w+g))
  (h5 : (0 < a)) : False := by
  omega

private theorem d113 (a b g t2 t4 w : Nat)
  (h0 : ((((((a+b+a))+(b+(a+b+a))+t2))+((((a+b+a))))+t4) < (((((w+g+a))+t2)+((a+b)))+t4)))
  (h1 : (((((w+g+a))+t2)+((a+b))) < ((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))) : False := by
  omega

private theorem d115 (a b g t2 t4 w : Nat)
  (h0 : ((((((a+b+a))+(b+(a+b+a))+t2))+((((a+b+a))))+t4) < (((((w+g+a))+t2)+((a+b)))+t4)))
  (h1 : (((((w+g+a))+t2)+((a+b))) < ((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))) : False := by
  omega

private theorem d99 (a b d g t2 t4 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : (g < w))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : ((b+(a+b+a)) ≤ t2))
  (h6 : (3*(((w+g+a))+t2)+((a+b))+2*(((d+a))+t2) < 2*((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)) ∨ 3*(((w+g+a))+t2)+((a+b)) < 2*(((a+b+a))+(b+(a+b+a))+t2)))
  (h7 : (((((w+g+a))+t2)+((a+b))) < ((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))))
  (h8 : (((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))+t4 < ((((w+g+a))+t2)+((a+b)))+((((a+b+a))+(b+(a+b+a))+t2))))
  (tree : Walk 2 .banL ⟨(((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))), (((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))+t4), (((((d+a))+t2))+t4), (((((w+g+a))+t2)+((a+b)))+t4), (((((a+b+a))+(b+(a+b+a))+t2))+((((a+b+a))))+t4), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t5,_,_,_,_,c4,t⟩ |
    ⟨t5,f5,_,_,c2,_,_,_,t⟩ |
    ⟨t5,_,_,_,_,_,_,t⟩ |
    ⟨t5,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨((((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))), ((((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))+t4)), ((((((d+a))+t2))+t4)), ((((((w+g+a))+t2)+((a+b)))+t4)), ((((((a+b+a))+(b+(a+b+a))+t2))+((((a+b+a))))+t4)), .long⟩ := validOf (m := .ban) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d101 a b d g t2 t4 w h2 h1 h3 h6 h4 h8 u4
  · have hh : Valid ⟨((((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))+t4)), ((((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))+(((((a+b+a))))+((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2))+t4)), ((((((d+a))+t2))+t4)), ((((((w+g+a))+t2)+((a+b)))+t4)), ((((((a+b+a))+(b+(a+b+a))+t2))+((((a+b+a))))+t4)+(((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))), .long⟩ := validOf (m := .ban) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d103 a b d g t2 t4 w u4 h1 h2 h4 h6 h3 h8
  · exact d105 a b g t2 t4 w h0 h1 c0 h3 h5 h2
  · exact d107 a b d g t2 t4 w h2 h7 h1 h4 h8 h6 h3 c4
  · exact d109 a b g t2 t4 w h0 h1 h2 c2 h3 h5
  · exact t
  · exact t
  · exact d111 a b g t2 t4 w h5 h1 h3 c0 h2 h0
  · exact d113 a b g t2 t4 w c1 h7
  · exact d115 a b g t2 t4 w c1 h7

private theorem d117 (a b g t2 w : Nat)
  (h0 : (((((a+b+a))))+((((a+b+a))+(b+(a+b+a))+t2)) < ((((w+g+a))+t2)+((a+b)))))
  (h1 : (((((w+g+a))+t2)+((a+b))) < ((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))) : False := by
  omega

private theorem d119 (a b g t2 w : Nat)
  (h0 : (((((a+b+a))))+((((a+b+a))+(b+(a+b+a))+t2)) < ((((w+g+a))+t2)+((a+b)))))
  (h1 : (((((w+g+a))+t2)+((a+b))) < ((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))) : False := by
  omega

private theorem d121 (a b g t2 w : Nat)
  (h0 : (((((a+b+a))+(b+(a+b+a))+t2)) < ((((w+g+a))+t2)+((a+b)))))
  (h1 : (0 < a))
  (h2 : (g < w))
  (h3 : (w < b)) : False := by
  omega

private theorem d123 (a b g t2 w : Nat)
  (h0 : (((((a+b+a))+(b+(a+b+a))+t2))+((((a+b+a)))) < ((((w+g+a))+t2)+((a+b)))))
  (h1 : (((((w+g+a))+t2)+((a+b))) < ((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)))) : False := by
  omega

private theorem d35 (a b d g t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : (g < w))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : ((b+(a+b+a)) ≤ t2))
  (h6 : (3*(((w+g+a))+t2)+((a+b))+2*(((d+a))+t2) < 2*((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)) ∨ 3*(((w+g+a))+t2)+((a+b)) < 2*(((a+b+a))+(b+(a+b+a))+t2)))
  (tree : Walk 3 .ban ⟨((((a+b+a)))), ((((a+b+a)))+(((a+b+a))+(b+(a+b+a))+t2)), ((((d+a))+t2)), ((((w+g+a))+t2)+((a+b))), ((((a+b+a))+(b+(a+b+a))+t2)), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t4,c0,c1,_,_,_,t⟩ |
    ⟨t4,f4,_,_,c2,_,_,_,t⟩ |
    ⟨t4,_,_,_,_,_,c5,t⟩ |
    ⟨t4,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · exact d36 a b d g t2 w h0 h1 h2 h3 h4 h5 h6 v3 t
  · exact d72 a b d g t2 w h0 h1 h2 h3 v3 t
  · exact d94 a b g t2 w v3 c0
  · exact d96 a b d g t2 t4 w h3 h2 c1 h5 h4 h1 c0 h0
  · exact d98 a b g t2 w c2 v3
  · exact d99 a b d g t2 t4 w h0 h1 h2 h3 h4 h5 h6 v3 c5 t
  · exact d117 a b g t2 w c2 v3
  · exact d119 a b g t2 w c0 v3
  · exact d121 a b g t2 w c1 h0 h3 h1
  · exact d123 a b g t2 w c4 v3

private theorem d125 (a b g t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (g < w))
  (h2 : (w < b))
  (h3 : ((((a+b+a))+(b+(a+b+a))+t2) < (((w+g+a))+t2)+((a+b)))) : False := by
  omega

private theorem d127 (a b g t2 w : Nat)
  (h0 : (w < b))
  (h1 : ((((a+b+a))+(b+(a+b+a))+t2) < (((w+g+a))+t2)+((a+b))))
  (h2 : (g < w))
  (h3 : (0 < a)) : False := by
  omega

private theorem d9 (a b d g t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : (g < w))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : ((b+(a+b+a)) ≤ t2))
  (tree : Walk 4 .ban ⟨(((a+b+a))), (((a+b+a))+(b+(a+b+a))+t2), (((d+a))+t2), (((w+g+a))+t2), ((a+b)), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t3,_,_,c2,_,_,t⟩ |
    ⟨t3,f3,c0,c1,_,_,_,_,t⟩ |
    ⟨t3,_,_,c2,_,_,_,t⟩ |
    ⟨t3,c0,c1,_,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d11 a b g t2 w h0 h1 h3 c0
  · exact d13 a b g t2 w h0 h1 h3 c0
  · exact d14 a b d g t2 w h0 h1 h3 t
  · exact d28 a b g t2 w h1 h3 h0 c2
  · exact d30 a b d g t2 t3 w h1 c0 c1 h2 h4 h0 h3 h5
  · exact d32 a b g t2 w c2 h1 h3 h0
  · exact d34 a b d g t2 t3 w h2 h0 h4 h1 h5 h3 c0 c1
  · exact d35 a b d g t2 w h0 h1 h2 h3 h4 h5 c2 t
  · exact d125 a b g t2 w h0 h3 h1 c0
  · exact d127 a b g t2 w h1 c0 h3 h0

private theorem d129 (a b g w : Nat)
  (h0 : (g < w))
  (h1 : (w < b))
  (h2 : (((a+b+a))+(a+b) < ((w+g+a))))
  (h3 : (0 < a)) : False := by
  omega

private theorem d131 (a b g t2 w : Nat)
  (h0 : ((b+(a+b+a))+t2 < ((w+g+a))+(a+b)))
  (h1 : (g < w))
  (h2 : (((a+b+a)) ≤ t2))
  (h3 : (0 < a))
  (h4 : (w < b)) : False := by
  omega

private theorem d133 (a b g w : Nat)
  (h0 : (g < w))
  (h1 : (w < b))
  (h2 : (0 < a))
  (h3 : (((a+b+a))+(a+b) < ((w+g+a)))) : False := by
  omega

private theorem d135 (a b g w : Nat)
  (h0 : ((((w+g+a))+(a+b)) < (((a+b+a))+(b+(a+b+a)))))
  (h1 : (((a+b+a))+(a+b) < ((w+g+a)))) : False := by
  omega

private theorem d139 (a b g w : Nat)
  (h0 : (b < w+g))
  (h1 : (g < w))
  (h2 : (0 < a))
  (h3 : ((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))) < ((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a))))))
  (h4 : (w < b)) : False := by
  omega

private theorem d141 (a b g w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : ((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))) < ((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a))))))
  (h4 : (g < w)) : False := by
  omega

private theorem d143 (a b g w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))) < 2*(((((w+g+a))+(a+b)+((a+b+a)))))))
  (h3 : (g < w)) : False := by
  omega

private theorem d145 (a b g w : Nat)
  (h0 : ((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))) < ((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a))))))
  (h1 : (b < w+g))
  (h2 : (w < b))
  (h3 : (g < w))
  (h4 : (0 < a)) : False := by
  omega

private theorem d147 (a b d g t4 w : Nat)
  (h0 : (0 < a))
  (h1 : (3*((((w+g+a))+(a+b)+((a+b+a))))+t4+2*((((d+a))+((a+b+a)))) < 2*((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))) ∨ 3*(((((w+g+a))+(a+b)+((a+b+a))))+t4) < 2*(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))) ∨ 3*(((((w+g+a))+(a+b)+((a+b+a))))+t4)+2*((((d+a))+((a+b+a)))) < 2*((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))+((((a+b+a)))))))
  (h2 : (w < b))
  (h3 : (b < w+g))
  (h4 : (g < w))
  (h5 : ((w+g+a) < (a+b+a)))
  (h6 : ((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))) ≤ t4)) : False := by
  omega

private theorem d149 (a b g w : Nat)
  (h0 : (b < w+g))
  (h1 : ((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))) < ((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a))))))
  (h2 : (g < w))
  (h3 : (0 < a))
  (h4 : (w < b)) : False := by
  omega

private theorem d152 (a b d g t4 w : Nat)
  (h0 : ((w+g+a) < (a+b+a)))
  (h1 : (3*((((w+g+a))+(a+b)+((a+b+a))))+t4+2*((((d+a))+((a+b+a)))) < 2*((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))) ∨ 3*(((((w+g+a))+(a+b)+((a+b+a))))+t4) < 2*(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))) ∨ 3*(((((w+g+a))+(a+b)+((a+b+a))))+t4)+2*((((d+a))+((a+b+a)))) < 2*((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))+((((a+b+a)))))))
  (h2 : (w < b))
  (h3 : (g < w))
  (h4 : (b < w+g))
  (h5 : (0 < a))
  (h6 : ((((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))+t4)) < 2*((((((w+g+a))+(a+b)+((a+b+a))))+t4)))) : False := by
  omega

private theorem d154 (a b d g t4 w : Nat)
  (h0 : (3*((((w+g+a))+(a+b)+((a+b+a))))+t4+2*((((d+a))+((a+b+a)))) < 2*((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))) ∨ 3*(((((w+g+a))+(a+b)+((a+b+a))))+t4) < 2*(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))) ∨ 3*(((((w+g+a))+(a+b)+((a+b+a))))+t4)+2*((((d+a))+((a+b+a)))) < 2*((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))+((((a+b+a)))))))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : (g < w))
  (h3 : (0 < a))
  (h4 : (w < b))
  (h5 : (b < w+g))
  (h6 : ((((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))+t4)) < 2*((((((w+g+a))+(a+b)+((a+b+a))))+t4)))) : False := by
  omega

private theorem d156 (a b g t4 t5 w : Nat)
  (h0 : (w < b))
  (h1 : (b < w+g))
  (h2 : (g < w))
  (h3 : (((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))+t4) ≤ t5))
  (h4 : (0 < a))
  (h5 : (((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+t5 < (((((w+g+a))+(a+b)+((a+b+a))))+t4)+(((((a+b+a))))))) : False := by
  omega

private theorem d158 (a b d g t4 w : Nat)
  (h0 : (0 < a))
  (h1 : (3*(((((w+g+a))+(a+b)+((a+b+a))))+t4)+((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))+t4)+(((((a+b+a)))))+2*(((((d+a))+((a+b+a))))+t4) < 2*(((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))+t4)) ∨ 3*((((((w+g+a))+(a+b)+((a+b+a))))+t4)+((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))+t4))+(((((a+b+a))))) < 2*((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))+t4)))
  (h2 : (b < w+g))
  (h3 : ((((b+(a+b+a)))) ≤ t4)) : False := by
  omega

private theorem d160 (a b d g t4 w : Nat)
  (h0 : (0 < a))
  (h1 : ((((b+(a+b+a)))) ≤ t4))
  (h2 : (3*(((((w+g+a))+(a+b)+((a+b+a))))+t4)+((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))+t4)+(((((a+b+a)))))+2*(((((d+a))+((a+b+a))))+t4) < 2*(((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))+t4)) ∨ 3*((((((w+g+a))+(a+b)+((a+b+a))))+t4)+((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))+t4))+(((((a+b+a))))) < 2*((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))+t4)))
  (h3 : (b < w+g)) : False := by
  omega

private theorem d150 (a b d g t4 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : (g < w))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : ((((b+(a+b+a)))) ≤ t4))
  (h6 : (3*((((w+g+a))+(a+b)+((a+b+a))))+t4+2*((((d+a))+((a+b+a)))) < 2*((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))) ∨ 3*(((((w+g+a))+(a+b)+((a+b+a))))+t4) < 2*(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))) ∨ 3*(((((w+g+a))+(a+b)+((a+b+a))))+t4)+2*((((d+a))+((a+b+a)))) < 2*((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))+((((a+b+a)))))))
  (tree : Walk 2 .banL ⟨((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))), ((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))+t4), (((((d+a))+((a+b+a))))+t4), (((((w+g+a))+(a+b)+((a+b+a))))+t4), (((((a+b+a))))), .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t5,c0,_,_,_,_,c5,t⟩ |
    ⟨t5,_,_,_,_,_,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · have hh : Valid ⟨(((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))), (((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))+t4)), ((((((d+a))+((a+b+a))))+t4)), ((((((w+g+a))+(a+b)+((a+b+a))))+t4)), ((((((a+b+a)))))+((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))+t4)), .long⟩ := validOf (m := .ban) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d152 a b d g t4 w h4 h6 h1 h3 h2 h0 u4
  · have hh : Valid ⟨(((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))+t4)), (((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))+t4)), ((((((d+a))+((a+b+a))))+t4)), ((((((w+g+a))+(a+b)+((a+b+a))))+t4)), ((((((a+b+a)))))), .long⟩ := validOf (m := .ban) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d154 a b d g t4 w h6 h4 h3 h0 h1 h2 u4
  · exact d156 a b g t4 t5 w h1 h2 h3 c0 h0 c5
  · exact t
  · exact d158 a b d g t4 w h0 c3 h2 h5
  · exact d160 a b d g t4 w h0 h5 c3 h2

private theorem d163 (a b g w : Nat)
  (h0 : (g < w))
  (h1 : (w < b))
  (h2 : ((((((b+(a+b+a)))))+((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))) < 2*((((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a)))))))) : False := by
  omega

private theorem d165 (a b g w : Nat)
  (h0 : ((((((b+(a+b+a)))))+((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))) < 2*((((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a))))))))
  (h1 : (w < b))
  (h2 : (g < w)) : False := by
  omega

private theorem d167 (a b g w : Nat)
  (h0 : ((((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a))))) < ((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))))
  (h1 : (((((b+(a+b+a)))))+((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))) < (((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a))))))) : False := by
  omega

private theorem d169 (a b d g t5 w : Nat)
  (h0 : (w < b))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : (b < w+g))
  (h3 : (((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))) ≤ t5))
  (h4 : (0 < a))
  (h5 : (g < w))
  (h6 : (3*(((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a)))))+t5+2*(((((d+a))+((a+b+a))))) < 2*(((((b+(a+b+a)))))+((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))) ∨ 3*((((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a)))))+t5) < 2*((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))) ∨ 3*((((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a)))))+t5)+2*(((((d+a))+((a+b+a))))) < 2*(((((b+(a+b+a)))))+((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))))) : False := by
  omega

private theorem d171 (a b g w : Nat)
  (h0 : (((((b+(a+b+a)))))+((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))) < (((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a)))))))
  (h1 : ((((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a))))) < ((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))))) : False := by
  omega

private theorem d174 (a b g t5 w : Nat)
  (h0 : (0 < a))
  (h1 : (b < w+g))
  (h2 : (w < b))
  (h3 : ((((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a))))) < ((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))))
  (h4 : (((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+t5 < (((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a)))))+((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))))
  (h5 : (g < w))
  (h6 : ((((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+((((b+(a+b+a)))))+t5) < ((((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a)))))+t5) ∨ (((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))))+(((((b+(a+b+a)))))+((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+t5) < ((((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a)))))+t5)+(((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+((((b+(a+b+a)))))+t5))) : False := by
  omega

private theorem d176 (a b g t5 w : Nat)
  (h0 : (w < b))
  (h1 : (0 < a))
  (h2 : (((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+t5 < (((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a)))))+((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))))
  (h3 : ((((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+((((b+(a+b+a)))))+t5) < ((((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a)))))+t5) ∨ (((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))))+(((((b+(a+b+a)))))+((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+t5) < ((((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a)))))+t5)+(((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+((((b+(a+b+a)))))+t5)))
  (h4 : (g < w))
  (h5 : ((((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a))))) < ((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))))
  (h6 : (b < w+g)) : False := by
  omega

private theorem d178 (a b g t5 w : Nat)
  (h0 : (w < b))
  (h1 : (g < w))
  (h2 : (0 < a))
  (h3 : ((((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))))+(((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+((((b+(a+b+a)))))+t5) < ((((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a)))))+t5)))
  (h4 : (b < w+g)) : False := by
  omega

private theorem d180 (a b g t5 w : Nat)
  (h0 : (b < w+g))
  (h1 : (g < w))
  (h2 : (w < b))
  (h3 : (((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+t5 < (((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a)))))+((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))))
  (h4 : (0 < a))
  (h5 : ((((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a))))) < ((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))))
  (h6 : ((((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+((((b+(a+b+a)))))+t5) < ((((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a)))))+t5) ∨ (((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))))+(((((b+(a+b+a)))))+((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+t5) < ((((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a)))))+t5)+(((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+((((b+(a+b+a)))))+t5))) : False := by
  omega

private theorem d182 (a b g t5 w : Nat)
  (h0 : (g < w))
  (h1 : (w < b))
  (h2 : (0 < a))
  (h3 : (b < w+g))
  (h4 : ((((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))))+(((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+((((b+(a+b+a)))))+t5) < ((((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a)))))+t5))) : False := by
  omega

private theorem d184 (a b g t5 w : Nat)
  (h0 : (w < b))
  (h1 : ((((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))))+(((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+((((b+(a+b+a)))))+t5) < ((((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a)))))+t5)))
  (h2 : (g < w))
  (h3 : (b < w+g))
  (h4 : (0 < a)) : False := by
  omega

private theorem d186 (a b g t5 w : Nat)
  (h0 : ((((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+((((b+(a+b+a)))))+t5) < ((((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a)))))+t5)))
  (h1 : ((((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a))))) < ((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))))) : False := by
  omega

private theorem d188 (a b g t5 w : Nat)
  (h0 : ((((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+((((b+(a+b+a)))))+t5) < ((((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a)))))+t5)))
  (h1 : ((((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a))))) < ((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))))) : False := by
  omega

private theorem d172 (a b d g t5 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : (g < w))
  (h4 : ((((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a))))) < ((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))))
  (h5 : (((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+t5 < (((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a)))))+((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))))
  (tree : Walk 1 .banL ⟨(((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))), (((((b+(a+b+a)))))+((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+t5), ((((((d+a))+((a+b+a)))))+t5), ((((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a)))))+t5), (((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+((((b+(a+b+a)))))+t5), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t6,_,_,_,_,c4,t⟩ |
    ⟨t6,f6,_,_,c2,_,_,_,t⟩ |
    ⟨t6,_,_,_,_,_,_,t⟩ |
    ⟨t6,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d174 a b g t5 w h0 h2 h1 h4 h5 h3 c2
  · exact d176 a b g t5 w h1 h0 h5 c2 h3 h4 h2
  · exact d178 a b g t5 w h1 h3 h0 c0 h2
  · exact d180 a b g t5 w h2 h3 h1 h5 h0 h4 c4
  · exact d182 a b g t5 w h3 h1 h0 h2 c2
  · exact t
  · exact t
  · exact d184 a b g t5 w h1 c0 h3 h2 h0
  · exact d186 a b g t5 w c1 h4
  · exact d188 a b g t5 w c1 h4

private theorem d190 (a b g w : Nat)
  (h0 : (((((b+(a+b+a)))))+((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))) < (((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a)))))))
  (h1 : ((((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a))))) < ((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))))) : False := by
  omega

private theorem d192 (a b g w : Nat)
  (h0 : (((((b+(a+b+a)))))+((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))) < (((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a)))))))
  (h1 : ((((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a))))) < ((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))))) : False := by
  omega

private theorem d194 (a b g w : Nat)
  (h0 : (b < w+g))
  (h1 : (w < b))
  (h2 : (((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))) < (((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a)))))))
  (h3 : (g < w))
  (h4 : (0 < a)) : False := by
  omega

private theorem d196 (a b g w : Nat)
  (h0 : ((((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a))))) < ((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))))
  (h1 : (((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+((((b+(a+b+a))))) < (((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a))))))) : False := by
  omega

private theorem d161 (a b d g w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : (g < w))
  (h4 : ((w+g+a) < (a+b+a)))
  (tree : Walk 2 .ban ⟨((((b+(a+b+a))))), ((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))), (((((d+a))+((a+b+a))))), (((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a))))), ((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t5,c0,c1,_,_,_,t⟩ |
    ⟨t5,f5,_,_,c2,_,_,_,t⟩ |
    ⟨t5,_,_,_,_,_,c5,t⟩ |
    ⟨t5,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · have hh : Valid ⟨(((((b+(a+b+a)))))), (((((b+(a+b+a)))))+((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))), ((((((d+a))+((a+b+a)))))), ((((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a)))))), (((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))), .long⟩ := validOf (m := .ban) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d163 a b g w h3 h1 u4
  · have hh : Valid ⟨(((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))), (((((b+(a+b+a)))))+((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))), ((((((d+a))+((a+b+a)))))), ((((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a)))))), (((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))))+((((b+(a+b+a)))))), .long⟩ := validOf (m := .ban) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d165 a b g w u4 h1 h3
  · exact d167 a b g w v3 c0
  · exact d169 a b d g t5 w h1 h4 h2 c0 h0 h3 c1
  · exact d171 a b g w c2 v3
  · exact d172 a b d g t5 w h0 h1 h2 h3 v3 c5 t
  · exact d190 a b g w c2 v3
  · exact d192 a b g w c0 v3
  · exact d194 a b g w h2 h1 c1 h3 h0
  · exact d196 a b g w v3 c4

private theorem d198 (a b g w : Nat)
  (h0 : (0 < a))
  (h1 : (b < w+g))
  (h2 : (w < b))
  (h3 : (g < w))
  (h4 : ((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))) < ((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a)))))) : False := by
  omega

private theorem d200 (a b g w : Nat)
  (h0 : (b < w+g))
  (h1 : ((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))) < ((((w+g+a))+(a+b)+((a+b+a))))+((((a+b+a))))))
  (h2 : (0 < a))
  (h3 : (w < b))
  (h4 : (g < w)) : False := by
  omega

private theorem d137 (a b d g w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : (g < w))
  (h4 : ((w+g+a) < (a+b+a)))
  (tree : Walk 3 .ban ⟨(((b+(a+b+a)))), (((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))), ((((d+a))+((a+b+a)))), ((((w+g+a))+(a+b)+((a+b+a)))), ((((a+b+a)))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t4,_,_,c2,_,_,t⟩ |
    ⟨t4,f4,c0,c1,_,_,_,_,t⟩ |
    ⟨t4,_,_,c2,_,_,_,t⟩ |
    ⟨t4,c0,c1,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d139 a b g w h2 h3 h0 c0 h1
  · exact d141 a b g w h0 h1 h2 c0 h3
  · have hh : Valid ⟨((((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))), ((((b+(a+b+a))))+(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a))))), (((((d+a))+((a+b+a))))), (((((w+g+a))+(a+b)+((a+b+a))))), (((((a+b+a))))), .short⟩ := validOf (m := .ban) (n := 2) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d143 a b g w h0 h1 u4 h3
  · exact d145 a b g w c2 h2 h1 h3 h0
  · exact d147 a b d g t4 w h0 c1 h1 h2 h3 h4 c0
  · exact d149 a b g w h2 c2 h3 h0 h1
  · exact d150 a b d g t4 w h0 h1 h2 h3 h4 c0 c1 t
  · exact d161 a b d g w h0 h1 h2 h3 h4 t
  · exact d198 a b g w h0 h2 h1 h3 c0
  · exact d200 a b g w h2 c0 h0 h1 h3

private theorem d202 (a b d g t3 w : Nat)
  (h0 : ((w+g+a) < (a+b+a)))
  (h1 : (w < b))
  (h2 : (g < w))
  (h3 : (3*(((w+g+a))+(a+b)+((a+b+a)))+t3+2*(((d+a))+((a+b+a))) < 2*(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))) ∨ 3*((((w+g+a))+(a+b)+((a+b+a)))+t3) < 2*(((a+b+a))+(b+(a+b+a))+((a+b+a))) ∨ 3*((((w+g+a))+(a+b)+((a+b+a)))+t3)+2*(((d+a))+((a+b+a))) < 2*(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))+(((a+b+a))))))
  (h4 : (b < w+g))
  (h5 : ((((a+b+a))+(b+(a+b+a))+((a+b+a))) ≤ t3))
  (h6 : (0 < a)) : False := by
  omega

private theorem d204 (a b g t3 w : Nat)
  (h0 : (((b+(a+b+a))) ≤ t3))
  (h1 : ((((a+b+a))+(b+(a+b+a))+((a+b+a)))+t3 < (((w+g+a))+(a+b)+((a+b+a)))+(((a+b+a)))))
  (h2 : (b < w+g))
  (h3 : (0 < a))
  (h4 : (g < w))
  (h5 : (w < b)) : False := by
  omega

private theorem d206 (a b d g w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : (3*(((w+g+a))+(a+b)+((a+b+a)))+((b+(a+b+a)))+(((a+b+a)))+2*(((d+a))+((a+b+a))) < 2*(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))) ∨ 3*((((w+g+a))+(a+b)+((a+b+a)))+((b+(a+b+a))))+(((a+b+a))) < 2*(((a+b+a))+(b+(a+b+a))+((a+b+a)))))
  (h4 : (g < w)) : False := by
  omega

private theorem d208 (a b d g w : Nat)
  (h0 : (w < b))
  (h1 : (3*(((w+g+a))+(a+b)+((a+b+a)))+((b+(a+b+a)))+(((a+b+a)))+2*(((d+a))+((a+b+a))) < 2*(((b+(a+b+a)))+(((a+b+a))+(b+(a+b+a))+((a+b+a)))) ∨ 3*((((w+g+a))+(a+b)+((a+b+a)))+((b+(a+b+a))))+(((a+b+a))) < 2*(((a+b+a))+(b+(a+b+a))+((a+b+a)))))
  (h2 : (b < w+g))
  (h3 : (g < w))
  (h4 : (0 < a)) : False := by
  omega

private theorem d136 (a b d g w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : (g < w))
  (h4 : ((w+g+a) < (a+b+a)))
  (tree : Walk 4 .twoVLV ⟨((b+(a+b+a))), (((a+b+a))+(b+(a+b+a))+((a+b+a))), (((d+a))+((a+b+a))), (((w+g+a))+(a+b)+((a+b+a))), (((a+b+a))), .forced⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t3,c0,c1,_,_,_,t⟩ |
    ⟨t3,c0,_,_,_,_,c5,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · exact d137 a b d g w h0 h1 h2 h3 h4 t
  · exact t
  · exact d202 a b d g t3 w h4 h1 h3 c1 h2 c0 h0
  · exact d204 a b g t3 w c0 c5 h2 h0 h3 h1
  · exact d206 a b d g w h0 h1 h2 c3 h3
  · exact d208 a b d g w h1 c3 h2 h3 h0

private theorem d210 (a b g w : Nat)
  (h0 : ((a+b)+((a+b+a)) < ((w+g+a))))
  (h1 : ((((w+g+a))+(a+b)+((a+b+a))) < (((a+b+a))+(b+(a+b+a))+((a+b+a))))) : False := by
  omega

private theorem d2 (a b d g w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : (g < w))
  (h4 : ((w+g+a) < (a+b+a)))
  (tree : Walk 5 .twoVL ⟨((a+b+a)), (b+(a+b+a)), ((d+a)), ((w+g+a)), (a+b), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t2,c0,_,_,_,_,t⟩ |
    ⟨t2,f2,_,_,c2,_,_,_,t⟩ |
    ⟨t2,c0,_,_,_,_,c5,t⟩ |
    ⟨t2,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,_,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · have hh : Valid ⟨(((a+b+a))), (((a+b+a))+(b+(a+b+a))), (((d+a))), (((w+g+a))), ((a+b)), .long⟩ := validOf (m := .ban) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d4 a b g w h4 h3 h1 h0 u4
  · have hh : Valid ⟨((b+(a+b+a))), (((a+b+a))+(b+(a+b+a))), (((d+a))), (((w+g+a))), ((a+b)+((a+b+a))), .long⟩ := validOf (m := .ban) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d6 a b g w h3 h4 h0 u4 h1
  · exact d8 a b g w h1 h0 h3 c0
  · exact d9 a b d g t2 w h0 h1 h2 h3 h4 c0 t
  · exact d129 a b g w h3 h1 c2 h0
  · exact d131 a b g t2 w c5 h3 c0 h0 h1
  · exact d133 a b g w h3 h1 h0 c2
  · have hh : Valid ⟨(((a+b+a))), (((a+b+a))+(b+(a+b+a))), (((d+a))), (((w+g+a))+(a+b)), ((b+(a+b+a))), .long⟩ := validOf (m := .ban) (n := 4) t
    obtain ⟨_,_,_,u3,_,_,_,_⟩ := hh
    exact d135 a b g w u3 c0
  · exact d136 a b d g w h0 h1 h2 h3 h4 t
  · have hh : Valid ⟨((b+(a+b+a))), (((a+b+a))+(b+(a+b+a))+((a+b+a))), (((d+a))+((a+b+a))), (((w+g+a))+(a+b)+((a+b+a))), (((a+b+a))), .long⟩ := validOf (m := .twoVLV) (n := 4) t
    obtain ⟨_,_,_,u3,_,_,_,_⟩ := hh
    exact d210 a b g w c4 u3

private theorem d1 (a b d g w : Nat)
  (h0 : (w < b))
  (h1 : (b < w+g))
  (h2 : (g < w))
  (tree : Walk 6 .twoV ⟨b, (a+b+a), (d+a), (w+g+a), a, .forced⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,v5,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t1,_,_,_,_,_,t⟩ |
    ⟨t1,_,_,_,_,_,_,t⟩ |
    ⟨_,_,_,_,t⟩ |
    ⟨_,_,_,_,_,t⟩
  · exact t
  · exact d2 a b d g w v5 h0 h1 h2 v3 t
  · exact t
  · exact t
  · exact t
  · exact t

private theorem d212 (a b d g w : Nat)
  (h0 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h1 : (b < w+g))
  (h2 : ((w+g+a) < (a+b+a)))
  (h3 : (g+a < w)) : False := by
  omega

theorem two1 (a b d g w : Nat)

  (tree : Walk 7 .two ⟨a, b, d, w, g, .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t0,_,_,_,_,_,t⟩ |
    ⟨t0,f0,_,_,_,_,_,_,t⟩ |
    ⟨t0,_,_,_,_,_,_,t⟩ |
    ⟨t0,_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,c1,_,_,t⟩ |
    ⟨c0,_,_,c3,c4,t⟩
  · exact t
  · exact t
  · exact t
  · exact t
  · exact t
  · exact t
  · exact t
  · exact t
  · exact d1 a b d g w v3 c0 c1 t
  · have hh : Valid ⟨b, (a+b+a), (d+a), (w+g+a), a, .long⟩ := validOf (m := .twoV) (n := 6) t
    obtain ⟨_,_,_,u3,_,_,_,_⟩ := hh
    exact d212 a b d g w c3 c0 u3 c4
end Five.Cuts
