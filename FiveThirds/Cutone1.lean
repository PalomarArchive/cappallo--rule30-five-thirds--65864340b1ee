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
private theorem d4 (a b d g t0 t1 w : Nat)
  (h0 : (0 < a))
  (h1 : (g < w+a))
  (h2 : (3*(w+t0)+t1+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+t1) < 2*(a+b+t0) ∨ 3*((w+t0)+t1)+2*(d+t0) < 2*(b+(a+b+t0)+(g+a+t0))))
  (h3 : (b+t0 < w+g))
  (h4 : (w < b))
  (h5 : ((a+b+t0)+t1 < (w+t0)+(g+a+t0)))
  (h6 : ((((a+b+t0))+(b+(a+b+t0)+t1)) < 2*(((w+t0)+t1)))) : False := by
  omega

private theorem d6 (a b d g t0 t1 w : Nat)
  (h0 : (0 < a))
  (h1 : ((a+b+t0)+t1 < (w+t0)+(g+a+t0)))
  (h2 : ((((a+b+t0))+(b+(a+b+t0)+t1)) < 2*(((w+t0)+t1))))
  (h3 : (3*(w+t0)+t1+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+t1) < 2*(a+b+t0) ∨ 3*((w+t0)+t1)+2*(d+t0) < 2*(b+(a+b+t0)+(g+a+t0))))
  (h4 : (g < w+a))
  (h5 : (b+t0 < w+g))
  (h6 : (w < b)) : False := by
  omega

private theorem d8 (a b g t0 t1 w : Nat)
  (h0 : (((a+b+t0))+((g+a+t0)+b+t1) < ((w+t0)+t1)))
  (h1 : (a ≤ t0))
  (h2 : ((a+b+t0)+t1 < (w+t0)+(g+a+t0)))
  (h3 : (b ≤ t1))
  (h4 : (b+t0 < w+g))
  (h5 : (g < w+a))
  (h6 : (w < b)) : False := by
  omega

private theorem d10 (a b d g t0 t1 t2 w : Nat)
  (h0 : (3*((w+t0)+t1)+t2+2*((d+t0)+t1) < 2*(((a+b+t0))+(b+(a+b+t0)+t1)) ∨ 3*(((w+t0)+t1)+t2) < 2*(b+(a+b+t0)+t1) ∨ 3*(((w+t0)+t1)+t2)+2*((d+t0)+t1) < 2*(((a+b+t0))+(b+(a+b+t0)+t1)+((g+a+t0)+b+t1))))
  (h1 : ((a+b+t0)+t1 < (w+t0)+(g+a+t0)))
  (h2 : (b+t0 < w+g))
  (h3 : (a ≤ t0))
  (h4 : (g < w+a))
  (h5 : (b ≤ t1))
  (h6 : ((b+(a+b+t0)+t1) ≤ t2))
  (h7 : (g ≤ b))
  (h8 : (a < b))
  (h9 : (w < b)) : False := by
  omega

private theorem d12 (a b g t0 t1 w : Nat)
  (h0 : ((a+b+t0)+t1 < (w+t0)+(g+a+t0)))
  (h1 : (b ≤ t1))
  (h2 : (a ≤ t0))
  (h3 : (b+t0 < w+g))
  (h4 : (g < w+a))
  (h5 : (((a+b+t0))+((g+a+t0)+b+t1) < ((w+t0)+t1)))
  (h6 : (w < b)) : False := by
  omega

private theorem d14 (a b g t0 t1 w : Nat)
  (h0 : (b ≤ t1))
  (h1 : (a ≤ t0))
  (h2 : (w < b))
  (h3 : (((a+b+t0))+((g+a+t0)+b+t1) < ((w+t0)+t1)))
  (h4 : (g < w+a))
  (h5 : ((a+b+t0)+t1 < (w+t0)+(g+a+t0)))
  (h6 : (b+t0 < w+g)) : False := by
  omega

private theorem d16 (a b g t0 t1 w : Nat)
  (h0 : (b+t0 < w+g))
  (h1 : (((g+a+t0)+b+t1) < ((w+t0)+t1)))
  (h2 : (g < w+a))
  (h3 : (w < b))
  (h4 : ((a+b+t0)+t1 < (w+t0)+(g+a+t0)))
  (h5 : (b ≤ t1)) : False := by
  omega

private theorem d18 (a b g t0 t1 w : Nat)
  (h0 : (((g+a+t0)+b+t1) < ((w+t0)+t1)))
  (h1 : (b+t0 < w+g))
  (h2 : (g < w+a))
  (h3 : ((a+b+t0)+t1 < (w+t0)+(g+a+t0)))
  (h4 : (b ≤ t1))
  (h5 : (w < b)) : False := by
  omega

private theorem d2 (a b d g t0 t1 w : Nat)
  (h0 : (0 < a))
  (h1 : (a < b))
  (h2 : (w < b))
  (h3 : (g ≤ b))
  (h4 : (g < w+a))
  (h5 : (a ≤ t0))
  (h6 : (b+t0 < w+g))
  (h7 : (b ≤ t1))
  (h8 : (3*(w+t0)+t1+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+t1) < 2*(a+b+t0) ∨ 3*((w+t0)+t1)+2*(d+t0) < 2*(b+(a+b+t0)+(g+a+t0))))
  (h9 : ((a+b+t0)+t1 < (w+t0)+(g+a+t0)))
  (tree : Walk 3 .oneLL ⟨((a+b+t0)), (b+(a+b+t0)+t1), ((d+t0)+t1), ((w+t0)+t1), ((g+a+t0)+b+t1), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t2,c0,c1,_,_,_,t⟩ |
    ⟨t2,f2,_,_,c2,_,_,_,t⟩ |
    ⟨t2,_,_,_,_,_,_,t⟩ |
    ⟨t2,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨(((a+b+t0))), (((a+b+t0))+(b+(a+b+t0)+t1)), (((d+t0)+t1)), (((w+t0)+t1)), (((g+a+t0)+b+t1)), .long⟩ := validOf (m := .any) (n := 2) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d4 a b d g t0 t1 w h0 h4 h8 h6 h2 h9 u4
  · have hh : Valid ⟨((b+(a+b+t0)+t1)), (((a+b+t0))+(b+(a+b+t0)+t1)), (((d+t0)+t1)), (((w+t0)+t1)), (((g+a+t0)+b+t1)+((a+b+t0))), .long⟩ := validOf (m := .any) (n := 2) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d6 a b d g t0 t1 w h0 h9 u4 h8 h4 h6 h2
  · exact d8 a b g t0 t1 w c0 h5 h9 h7 h6 h4 h2
  · exact d10 a b d g t0 t1 t2 w c1 h9 h6 h5 h4 h7 c0 h3 h1 h2
  · exact d12 a b g t0 t1 w h9 h7 h5 h6 h4 c2 h2
  · exact t
  · exact t
  · exact d14 a b g t0 t1 w h7 h5 h2 c0 h4 h9 h6
  · exact d16 a b g t0 t1 w h6 c1 h4 h2 h9 h7
  · exact d18 a b g t0 t1 w c1 h6 h4 h9 h7 h2

private theorem d20 (a b g t0 w : Nat)
  (h0 : (b+(g+a+t0) < (w+t0)))
  (h1 : (a ≤ t0))
  (h2 : (w < b))
  (h3 : (0 < a))
  (h4 : (b+t0 < w+g)) : False := by
  omega

private theorem d1 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (a < b))
  (h2 : (w < b))
  (h3 : (g ≤ b))
  (h4 : (g < w+a))
  (h5 : (a ≤ t0))
  (h6 : (b+t0 < w+g))
  (tree : Walk 4 .oneL ⟨b, (a+b+t0), (d+t0), (w+t0), (g+a+t0), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t1,_,_,_,_,_,t⟩ |
    ⟨t1,f1,_,_,_,_,_,_,t⟩ |
    ⟨t1,c0,c1,_,_,_,c5,t⟩ |
    ⟨t1,_,_,c2,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,_,t⟩ |
    ⟨_,_,_,_,_,t⟩
  · exact t
  · exact t
  · exact t
  · exact t
  · exact t
  · exact d2 a b d g t0 t1 w h0 h1 h2 h3 h4 h5 h6 c0 c1 c5 t
  · exact d20 a b g t0 w c2 h5 h2 h0 h6
  · exact t
  · exact t
  · exact t

private theorem d24 (a b g t0 t1 w : Nat)
  (h0 : (0 < a))
  (h1 : ((b+(a+b+t0)+t1) < ((w+t0)+t1)+g))
  (h2 : (a+g < w))
  (h3 : (w < b)) : False := by
  omega

private theorem d26 (a b g t0 t1 w : Nat)
  (h0 : (a+g < w))
  (h1 : (0 < a))
  (h2 : (w < b))
  (h3 : ((b+(a+b+t0)+t1) < ((w+t0)+t1)+g)) : False := by
  omega

private theorem d29 (a b g t0 t1 w : Nat)
  (h0 : (0 < a))
  (h1 : (((b+(a+b+t0)+t1)) < (((w+t0)+t1))+g))
  (h2 : (w < b))
  (h3 : (a+g < w)) : False := by
  omega

private theorem d31 (a b g t0 t1 w : Nat)
  (h0 : (0 < a))
  (h1 : (((b+(a+b+t0)+t1)) < (((w+t0)+t1))+g))
  (h2 : (w < b))
  (h3 : (a+g < w)) : False := by
  omega

private theorem d33 (a b g t0 t1 w : Nat)
  (h0 : (0 < a))
  (h1 : (a+g < w))
  (h2 : (((b+(a+b+t0)+t1)) < (((w+t0)+t1))+g))
  (h3 : (w < b)) : False := by
  omega

private theorem d35 (a b g t0 t1 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (((b+(a+b+t0)+t1)) < (((w+t0)+t1))+g))
  (h3 : (a+g < w)) : False := by
  omega

private theorem d37 (a b g t0 t1 w : Nat)
  (h0 : (0 < a))
  (h1 : (a+g < w))
  (h2 : (w < b))
  (h3 : (((b+(a+b+t0)+t1)) < (((w+t0)+t1))+g)) : False := by
  omega

private theorem d39 (a b g t0 t1 w : Nat)
  (h0 : (a+g < w))
  (h1 : (w < b))
  (h2 : (((b+(a+b+t0)+t1)) < (((w+t0)+t1))+g))
  (h3 : (0 < a)) : False := by
  omega

private theorem d27 (a b d g t0 t1 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (tree : Walk 2 .any ⟨((b+(a+b+t0)+t1)), (((a+b+t0))+(b+(a+b+t0)+t1)), (((d+t0)+t1)), (((w+t0)+t1)), g, .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨t3,_,_,c2,_,_,_,t⟩ |
    ⟨t3,_,_,c2,_,_,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d29 a b g t0 t1 w h0 c0 h1 h2
  · exact d31 a b g t0 t1 w h0 c0 h1 h2
  · exact d33 a b g t0 t1 w h0 h2 c2 h1
  · exact d35 a b g t0 t1 w h0 h1 c2 h2
  · exact d37 a b g t0 t1 w h0 h2 h1 c0
  · exact d39 a b g t0 t1 w h2 h1 c0 h0

private theorem d41 (a b g t0 t1 w : Nat)
  (h0 : (a+g < w))
  (h1 : ((b+(a+b+t0)+t1) < ((w+t0)+t1)+g))
  (h2 : (0 < a))
  (h3 : (w < b)) : False := by
  omega

private theorem d43 (a b d g t0 t1 t2 w : Nat)
  (h0 : (a+g < w))
  (h1 : (a ≤ t0))
  (h2 : (b ≤ t1))
  (h3 : (0 < g))
  (h4 : ((b+(a+b+t0)+t1) ≤ t2))
  (h5 : (0 < a))
  (h6 : (w < b))
  (h7 : (3*((w+t0)+t1)+t2+2*((d+t0)+t1) < 2*(((a+b+t0))+(b+(a+b+t0)+t1)) ∨ 3*(((w+t0)+t1)+t2) < 2*(b+(a+b+t0)+t1) ∨ 3*(((w+t0)+t1)+t2)+2*((d+t0)+t1) < 2*(((a+b+t0))+(b+(a+b+t0)+t1)+g))) : False := by
  omega

private theorem d46 (a b d g t0 t1 w : Nat)
  (h0 : (3*((w+t0)+t1)+g+2*((d+t0)+t1) < 2*(((a+b+t0))+(b+(a+b+t0)+t1)) ∨ 3*((w+t0)+t1)+g < 2*(b+(a+b+t0)+t1)))
  (h1 : (b ≤ t1))
  (h2 : (a+g < w))
  (h3 : (a ≤ t0))
  (h4 : (((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+t1))) < 2*((((w+t0)+t1)+g))))
  (h5 : (0 < a)) : False := by
  omega

private theorem d48 (a b d g t0 t1 w : Nat)
  (h0 : (((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+t1))) < 2*((((w+t0)+t1)+g))))
  (h1 : (a ≤ t0))
  (h2 : (0 < a))
  (h3 : (b ≤ t1))
  (h4 : (3*((w+t0)+t1)+g+2*((d+t0)+t1) < 2*(((a+b+t0))+(b+(a+b+t0)+t1)) ∨ 3*((w+t0)+t1)+g < 2*(b+(a+b+t0)+t1)))
  (h5 : (a+g < w)) : False := by
  omega

private theorem d50 (a b g t0 t1 w : Nat)
  (h0 : ((((a+b+t0)))+((b+(a+b+t0)+t1)) < (((w+t0)+t1)+g)))
  (h1 : ((((w+t0)+t1)+g) < (((a+b+t0))+(b+(a+b+t0)+t1)))) : False := by
  omega

private theorem d52 (a b d g t0 t1 t3 w : Nat)
  (h0 : (a+g < w))
  (h1 : (a ≤ t0))
  (h2 : ((((a+b+t0))+(b+(a+b+t0)+t1)) < 2*(((w+t0)+t1)+g)))
  (h3 : (0 < a))
  (h4 : (3*(((w+t0)+t1)+g)+t3+2*(((d+t0)+t1)) < 2*((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+t1))) ∨ 3*((((w+t0)+t1)+g)+t3) < 2*(((a+b+t0))+(b+(a+b+t0)+t1)) ∨ 3*((((w+t0)+t1)+g)+t3)+2*(((d+t0)+t1)) < 2*((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+t1))+((b+(a+b+t0)+t1)))))
  (h5 : (w < b))
  (h6 : (0 < g))
  (h7 : ((((a+b+t0))+(b+(a+b+t0)+t1)) ≤ t3))
  (h8 : (((b+(a+b+t0)+t1)) < (((w+t0)+t1)+g) ∨ (((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+t1)) < (((w+t0)+t1)+g)+((b+(a+b+t0)+t1)))) : False := by
  omega

private theorem d54 (a b g t0 t1 w : Nat)
  (h0 : ((((a+b+t0)))+((b+(a+b+t0)+t1)) < (((w+t0)+t1)+g)))
  (h1 : ((((w+t0)+t1)+g) < (((a+b+t0))+(b+(a+b+t0)+t1)))) : False := by
  omega

private theorem d57 (a b d g t0 t1 t3 w : Nat)
  (h0 : (0 < a))
  (h1 : (a+g < w))
  (h2 : (0 < g))
  (h3 : ((((a+b+t0))+(b+(a+b+t0)+t1))+t3 < (((w+t0)+t1)+g)+((b+(a+b+t0)+t1))))
  (h4 : (a ≤ t0))
  (h5 : (w < b))
  (h6 : (3*(((w+t0)+t1)+g)+t3+2*(((d+t0)+t1)) < 2*((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+t1))) ∨ 3*((((w+t0)+t1)+g)+t3) < 2*(((a+b+t0))+(b+(a+b+t0)+t1)) ∨ 3*((((w+t0)+t1)+g)+t3)+2*(((d+t0)+t1)) < 2*((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+t1))+((b+(a+b+t0)+t1)))))
  (h7 : ((((((a+b+t0))+(b+(a+b+t0)+t1)))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+t1))+t3)) < 2*(((((w+t0)+t1)+g)+t3)))) : False := by
  omega

private theorem d59 (a b d g t0 t1 t3 w : Nat)
  (h0 : (0 < a))
  (h1 : (a ≤ t0))
  (h2 : (3*(((w+t0)+t1)+g)+t3+2*(((d+t0)+t1)) < 2*((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+t1))) ∨ 3*((((w+t0)+t1)+g)+t3) < 2*(((a+b+t0))+(b+(a+b+t0)+t1)) ∨ 3*((((w+t0)+t1)+g)+t3)+2*(((d+t0)+t1)) < 2*((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+t1))+((b+(a+b+t0)+t1)))))
  (h3 : (w < b))
  (h4 : (a+g < w))
  (h5 : ((((((a+b+t0))+(b+(a+b+t0)+t1)))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+t1))+t3)) < 2*(((((w+t0)+t1)+g)+t3))))
  (h6 : ((((a+b+t0))+(b+(a+b+t0)+t1))+t3 < (((w+t0)+t1)+g)+((b+(a+b+t0)+t1))))
  (h7 : (0 < g)) : False := by
  omega

private theorem d61 (a b g t0 t1 t3 w : Nat)
  (h0 : ((((a+b+t0))) ≤ t3))
  (h1 : (((((a+b+t0))+(b+(a+b+t0)+t1)))+(((b+(a+b+t0)+t1))+(((a+b+t0)))+t3) < ((((w+t0)+t1)+g)+t3)))
  (h2 : ((((a+b+t0))+(b+(a+b+t0)+t1))+t3 < (((w+t0)+t1)+g)+((b+(a+b+t0)+t1))))
  (h3 : (0 < a))
  (h4 : (w < b))
  (h5 : (0 < g))
  (h6 : (a ≤ t0))
  (h7 : (a+g < w)) : False := by
  omega

private theorem d63 (a b d g t0 t1 t3 t4 w : Nat)
  (h0 : ((((a+b+t0))+(b+(a+b+t0)+t1))+t3 < (((w+t0)+t1)+g)+((b+(a+b+t0)+t1))))
  (h1 : (0 < g))
  (h2 : ((((w+t0)+t1)+g) < (((a+b+t0))+(b+(a+b+t0)+t1))))
  (h3 : (a ≤ t0))
  (h4 : (3*((((w+t0)+t1)+g)+t3)+t4+2*((((d+t0)+t1))+t3) < 2*(((((a+b+t0))+(b+(a+b+t0)+t1)))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+t1))+t3)) ∨ 3*(((((w+t0)+t1)+g)+t3)+t4) < 2*((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+t1))+t3) ∨ 3*(((((w+t0)+t1)+g)+t3)+t4)+2*((((d+t0)+t1))+t3) < 2*(((((a+b+t0))+(b+(a+b+t0)+t1)))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+t1))+t3)+(((b+(a+b+t0)+t1))+(((a+b+t0)))+t3))))
  (h5 : (((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+t1))+t3) ≤ t4))
  (h6 : (w < b))
  (h7 : (0 < a))
  (h8 : (a+g < w))
  (h9 : ((((b+(a+b+t0)+t1))+(((a+b+t0)))+t3) < ((((w+t0)+t1)+g)+t3) ∨ ((((a+b+t0))+(b+(a+b+t0)+t1)))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+t1))+t3) < ((((w+t0)+t1)+g)+t3)+(((b+(a+b+t0)+t1))+(((a+b+t0)))+t3))) : False := by
  omega

private theorem d65 (a b g t0 t1 t3 w : Nat)
  (h0 : (0 < a))
  (h1 : (((((a+b+t0))+(b+(a+b+t0)+t1)))+(((b+(a+b+t0)+t1))+(((a+b+t0)))+t3) < ((((w+t0)+t1)+g)+t3)))
  (h2 : ((((a+b+t0))+(b+(a+b+t0)+t1))+t3 < (((w+t0)+t1)+g)+((b+(a+b+t0)+t1))))
  (h3 : ((((a+b+t0))) ≤ t3))
  (h4 : (a ≤ t0))
  (h5 : (w < b))
  (h6 : (a+g < w))
  (h7 : (0 < g)) : False := by
  omega

private theorem d67 (a b d g t0 t1 t3 w : Nat)
  (h0 : ((((a+b+t0))+(b+(a+b+t0)+t1))+t3 < (((w+t0)+t1)+g)+((b+(a+b+t0)+t1))))
  (h1 : (a+g < w))
  (h2 : (0 < a))
  (h3 : ((((w+t0)+t1)+g) < (((a+b+t0))+(b+(a+b+t0)+t1))))
  (h4 : (w < b))
  (h5 : (a ≤ t0))
  (h6 : ((((b+(a+b+t0)+t1))+(((a+b+t0)))+t3) < ((((w+t0)+t1)+g)+t3) ∨ ((((a+b+t0))+(b+(a+b+t0)+t1)))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+t1))+t3) < ((((w+t0)+t1)+g)+t3)+(((b+(a+b+t0)+t1))+(((a+b+t0)))+t3)))
  (h7 : (3*(((w+t0)+t1)+g)+t3+2*(((d+t0)+t1)) < 2*((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+t1))) ∨ 3*((((w+t0)+t1)+g)+t3) < 2*(((a+b+t0))+(b+(a+b+t0)+t1)) ∨ 3*((((w+t0)+t1)+g)+t3)+2*(((d+t0)+t1)) < 2*((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+t1))+((b+(a+b+t0)+t1)))))
  (h8 : (0 < g)) : False := by
  omega

private theorem d69 (a b g t0 t1 t3 w : Nat)
  (h0 : (a+g < w))
  (h1 : (((((a+b+t0))+(b+(a+b+t0)+t1)))+(((b+(a+b+t0)+t1))+(((a+b+t0)))+t3) < ((((w+t0)+t1)+g)+t3)))
  (h2 : (0 < a))
  (h3 : ((((a+b+t0))) ≤ t3))
  (h4 : (a ≤ t0))
  (h5 : (w < b))
  (h6 : ((((a+b+t0))+(b+(a+b+t0)+t1))+t3 < (((w+t0)+t1)+g)+((b+(a+b+t0)+t1))))
  (h7 : (0 < g)) : False := by
  omega

private theorem d71 (a b g t0 t1 t3 w : Nat)
  (h0 : ((((a+b+t0))+(b+(a+b+t0)+t1))+t3 < (((w+t0)+t1)+g)+((b+(a+b+t0)+t1))))
  (h1 : (a ≤ t0))
  (h2 : (0 < g))
  (h3 : ((((a+b+t0))) ≤ t3))
  (h4 : (a+g < w))
  (h5 : (((((a+b+t0))+(b+(a+b+t0)+t1)))+(((b+(a+b+t0)+t1))+(((a+b+t0)))+t3) < ((((w+t0)+t1)+g)+t3)))
  (h6 : (w < b))
  (h7 : (0 < a)) : False := by
  omega

private theorem d73 (a b g t0 t1 t3 w : Nat)
  (h0 : ((((b+(a+b+t0)+t1))+(((a+b+t0)))+t3) < ((((w+t0)+t1)+g)+t3)))
  (h1 : ((((w+t0)+t1)+g) < (((a+b+t0))+(b+(a+b+t0)+t1)))) : False := by
  omega

private theorem d75 (a b g t0 t1 t3 w : Nat)
  (h0 : ((((b+(a+b+t0)+t1))+(((a+b+t0)))+t3) < ((((w+t0)+t1)+g)+t3)))
  (h1 : ((((w+t0)+t1)+g) < (((a+b+t0))+(b+(a+b+t0)+t1)))) : False := by
  omega

private theorem d55 (a b d g t0 t1 t3 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (a ≤ t0))
  (h4 : (a+g < w))
  (h5 : ((((w+t0)+t1)+g) < (((a+b+t0))+(b+(a+b+t0)+t1))))
  (h6 : ((((a+b+t0))) ≤ t3))
  (h7 : (3*(((w+t0)+t1)+g)+t3+2*(((d+t0)+t1)) < 2*((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+t1))) ∨ 3*((((w+t0)+t1)+g)+t3) < 2*(((a+b+t0))+(b+(a+b+t0)+t1)) ∨ 3*((((w+t0)+t1)+g)+t3)+2*(((d+t0)+t1)) < 2*((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+t1))+((b+(a+b+t0)+t1)))))
  (h8 : ((((a+b+t0))+(b+(a+b+t0)+t1))+t3 < (((w+t0)+t1)+g)+((b+(a+b+t0)+t1))))
  (tree : Walk 1 .any ⟨((((a+b+t0))+(b+(a+b+t0)+t1))), ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+t1))+t3), ((((d+t0)+t1))+t3), ((((w+t0)+t1)+g)+t3), (((b+(a+b+t0)+t1))+(((a+b+t0)))+t3), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t4,c0,c1,_,_,c4,t⟩ |
    ⟨t4,f4,_,_,c2,_,_,_,t⟩ |
    ⟨t4,_,_,_,_,c4,_,t⟩ |
    ⟨t4,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨(((((a+b+t0))+(b+(a+b+t0)+t1)))), (((((a+b+t0))+(b+(a+b+t0)+t1)))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+t1))+t3)), (((((d+t0)+t1))+t3)), (((((w+t0)+t1)+g)+t3)), ((((b+(a+b+t0)+t1))+(((a+b+t0)))+t3)), .long⟩ := validOf (m := .any) (n := 0) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d57 a b d g t0 t1 t3 w h0 h4 h2 h8 h3 h1 h7 u4
  · have hh : Valid ⟨(((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+t1))+t3)), (((((a+b+t0))+(b+(a+b+t0)+t1)))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+t1))+t3)), (((((d+t0)+t1))+t3)), (((((w+t0)+t1)+g)+t3)), ((((b+(a+b+t0)+t1))+(((a+b+t0)))+t3)+((((a+b+t0))+(b+(a+b+t0)+t1)))), .long⟩ := validOf (m := .any) (n := 0) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d59 a b d g t0 t1 t3 w h0 h3 h7 h1 h4 u4 h8 h2
  · exact d61 a b g t0 t1 t3 w h6 c0 h8 h0 h1 h2 h3 h4
  · exact d63 a b d g t0 t1 t3 t4 w h8 h2 h5 h3 c1 c0 h1 h0 h4 c4
  · exact d65 a b g t0 t1 t3 w h0 c2 h8 h6 h3 h1 h4 h2
  · exact d67 a b d g t0 t1 t3 w h8 h4 h0 h5 h1 h3 c4 h7 h2
  · exact d69 a b g t0 t1 t3 w h4 c2 h0 h6 h3 h1 h8 h2
  · exact d71 a b g t0 t1 t3 w h8 h3 h2 h6 h4 c0 h1 h0
  · exact d73 a b g t0 t1 t3 w c1 h5
  · exact d75 a b g t0 t1 t3 w c1 h5

private theorem d77 (a b g t0 t1 w : Nat)
  (h0 : ((((a+b+t0)))+((b+(a+b+t0)+t1)) < (((w+t0)+t1)+g)))
  (h1 : ((((w+t0)+t1)+g) < (((a+b+t0))+(b+(a+b+t0)+t1)))) : False := by
  omega

private theorem d79 (a b g t0 t1 w : Nat)
  (h0 : ((((w+t0)+t1)+g) < (((a+b+t0))+(b+(a+b+t0)+t1))))
  (h1 : ((((a+b+t0)))+((b+(a+b+t0)+t1)) < (((w+t0)+t1)+g))) : False := by
  omega

private theorem d81 (a b g t0 t1 w : Nat)
  (h0 : (0 < a))
  (h1 : (a+g < w))
  (h2 : (((b+(a+b+t0)+t1)) < (((w+t0)+t1)+g)))
  (h3 : (w < b)) : False := by
  omega

private theorem d83 (a b g t0 t1 w : Nat)
  (h0 : ((((w+t0)+t1)+g) < (((a+b+t0))+(b+(a+b+t0)+t1))))
  (h1 : (((b+(a+b+t0)+t1))+(((a+b+t0))) < (((w+t0)+t1)+g))) : False := by
  omega

private theorem d44 (a b d g t0 t1 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (a ≤ t0))
  (h4 : (a+g < w))
  (h5 : (b ≤ t1))
  (h6 : (3*((w+t0)+t1)+g+2*((d+t0)+t1) < 2*(((a+b+t0))+(b+(a+b+t0)+t1)) ∨ 3*((w+t0)+t1)+g < 2*(b+(a+b+t0)+t1)))
  (tree : Walk 2 .any ⟨(((a+b+t0))), (((a+b+t0))+(b+(a+b+t0)+t1)), (((d+t0)+t1)), (((w+t0)+t1)+g), ((b+(a+b+t0)+t1)), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,v4,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t3,c0,c1,_,_,c4,t⟩ |
    ⟨t3,f3,_,_,c2,_,_,_,t⟩ |
    ⟨t3,c0,c1,_,_,_,c5,t⟩ |
    ⟨t3,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · have hh : Valid ⟨((((a+b+t0)))), ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+t1))), ((((d+t0)+t1))), ((((w+t0)+t1)+g)), (((b+(a+b+t0)+t1))), .long⟩ := validOf (m := .any) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d46 a b d g t0 t1 w h6 h5 h4 h3 u4 h0
  · have hh : Valid ⟨((((a+b+t0))+(b+(a+b+t0)+t1))), ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+t1))), ((((d+t0)+t1))), ((((w+t0)+t1)+g)), (((b+(a+b+t0)+t1))+(((a+b+t0)))), .long⟩ := validOf (m := .any) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d48 a b d g t0 t1 w u4 h3 h0 h5 h6 h4
  · exact d50 a b g t0 t1 w c0 v3
  · exact d52 a b d g t0 t1 t3 w h4 h3 v4 h0 c1 h1 h2 c0 c4
  · exact d54 a b g t0 t1 w c2 v3
  · exact d55 a b d g t0 t1 t3 w h0 h1 h2 h3 h4 v3 c0 c1 c5 t
  · exact d77 a b g t0 t1 w c2 v3
  · exact d79 a b g t0 t1 w v3 c0
  · exact d81 a b g t0 t1 w h0 h4 c1 h1
  · exact d83 a b g t0 t1 w v3 c4

private theorem d85 (a b g t0 t1 w : Nat)
  (h0 : (w < b))
  (h1 : ((b+(a+b+t0)+t1) < ((w+t0)+t1)+g))
  (h2 : (a+g < w))
  (h3 : (0 < a)) : False := by
  omega

private theorem d87 (a b g t0 t1 w : Nat)
  (h0 : (0 < a))
  (h1 : ((b+(a+b+t0)+t1) < ((w+t0)+t1)+g))
  (h2 : (w < b))
  (h3 : (a+g < w)) : False := by
  omega

private theorem d22 (a b d g t0 t1 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a ≤ t0))
  (h3 : (a+g < w))
  (h4 : (b ≤ t1))
  (tree : Walk 3 .oneLL ⟨((a+b+t0)), (b+(a+b+t0)+t1), ((d+t0)+t1), ((w+t0)+t1), g, .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,v5,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t2,_,_,c2,_,_,t⟩ |
    ⟨t2,f2,c0,c1,_,_,_,_,t⟩ |
    ⟨t2,_,_,_,_,_,_,t⟩ |
    ⟨t2,_,_,_,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d24 a b g t0 t1 w h0 c0 h3 h1
  · exact d26 a b g t0 t1 w h3 h0 h1 c0
  · exact d27 a b d g t0 t1 w h0 h1 h3 t
  · exact d41 a b g t0 t1 w h3 c2 h0 h1
  · exact d43 a b d g t0 t1 t2 w h3 h2 h4 v5 c0 h0 h1 c1
  · exact t
  · exact t
  · exact d44 a b d g t0 t1 w h0 h1 v5 h2 h3 h4 c2 t
  · exact d85 a b g t0 t1 w h1 c0 h3 h0
  · exact d87 a b g t0 t1 w h0 c0 h1 h3

private theorem d21 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a ≤ t0))
  (h3 : (a+g < w))
  (tree : Walk 4 .oneL ⟨b, (a+b+t0), (d+t0), (w+t0), g, .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t1,_,_,_,_,_,_,t⟩ |
    ⟨t1,c0,_,_,_,_,t⟩ |
    ⟨_,_,_,_,t⟩ |
    ⟨_,_,_,_,_,t⟩
  · exact t
  · exact t
  · exact t
  · exact d22 a b d g t0 t1 w h0 h1 h2 h3 c0 t
  · exact t
  · exact t

theorem one1 (a b d g w : Nat)

  (tree : Walk 5 .one ⟨a, b, d, w, g, .long⟩) : False := by
  obtain ⟨⟨v0,v1,_,v3,_,_,v6,v7⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t0,_,_,_,_,_,t⟩ |
    ⟨t0,f0,_,_,_,_,_,_,t⟩ |
    ⟨t0,c0,_,_,_,_,c5,t⟩ |
    ⟨t0,c0,_,c2,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,_,t⟩ |
    ⟨_,_,_,_,_,t⟩
  · exact t
  · exact t
  · exact t
  · exact t
  · exact t
  · exact d1 a b d g t0 w v0 v1 v3 v6 v7 c0 c5 t
  · exact d21 a b d g t0 w v0 v3 c0 c2 t
  · exact t
  · exact t
  · exact t
end Five.Cuts
