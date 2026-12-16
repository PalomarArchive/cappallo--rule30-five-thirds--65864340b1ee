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
private theorem d3 (a b g w : Nat)
  (h0 : (b+g < w+a))
  (h1 : (w < b))
  (h2 : ((a+b) < w+g)) : False := by
  omega

private theorem d5 (a b g w : Nat)
  (h0 : (w < b))
  (h1 : ((a+b) < w+g))
  (h2 : (b+g < w+a)) : False := by
  omega

private theorem d7 (b g w : Nat)
  (h0 : (b+g < w))
  (h1 : (w < b))
  (h2 : (0 < g)) : False := by
  omega

private theorem d9 (a b g w : Nat)
  (h0 : (b+g < w+a))
  (h1 : (w < b))
  (h2 : ((a+b) < w+g)) : False := by
  omega

private theorem d11 (b g w : Nat)
  (h0 : (b+g < w))
  (h1 : (w < b))
  (h2 : (0 < g)) : False := by
  omega

private theorem d13 (a b g w : Nat)
  (h0 : (b+g < w+a))
  (h1 : (w < b))
  (h2 : ((a+b) < w+g)) : False := by
  omega

private theorem d15 (b g w : Nat)
  (h0 : (w < b))
  (h1 : (b+g < w))
  (h2 : (0 < g)) : False := by
  omega

private theorem d17 (b g w : Nat)
  (h0 : (b+g < w))
  (h1 : (w < b))
  (h2 : (0 < g)) : False := by
  omega

private theorem d19 (a b g w : Nat)
  (h0 : (b+g < w+a))
  (h1 : (w < b))
  (h2 : ((a+b) < w+g)) : False := by
  omega

private theorem d21 (a b g w : Nat)
  (h0 : (b+g < w+a))
  (h1 : (w < b))
  (h2 : ((a+b) < w+g)) : False := by
  omega

private theorem d1 (a b d g w : Nat)
  (h0 : (w < b))
  (h1 : (b+g < w+a))
  (tree : Walk 10 .banBoth ⟨b, (a+b), d, w, g, .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,v5,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t1,_,_,c2,_,_,t⟩ |
    ⟨t1,f1,_,_,c2,_,_,_,t⟩ |
    ⟨t1,_,_,c2,_,_,_,t⟩ |
    ⟨t1,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d3 a b g w h1 h0 c0
  · exact d5 a b g w h0 c0 h1
  · exact d7 b g w c0 h0 v5
  · exact d9 a b g w h1 h0 c2
  · exact d11 b g w c2 h0 v5
  · exact d13 a b g w h1 h0 c2
  · exact d15 b g w h0 c2 v5
  · exact d17 b g w c0 h0 v5
  · exact d19 a b g w h1 h0 c0
  · exact d21 a b g w h1 h0 c0

private theorem d24 (a b g t0 w : Nat)
  (h0 : (w < b))
  (h1 : ((a+b+t0) < (w+t0)+g))
  (h2 : (b+g < w+a)) : False := by
  omega

private theorem d26 (a b g t0 w : Nat)
  (h0 : ((a+b+t0) < (w+t0)+g))
  (h1 : (b+g < w+a))
  (h2 : (w < b)) : False := by
  omega

private theorem d29 (a b g t0 w : Nat)
  (h0 : (((a+b+t0)) < ((w+t0))+g))
  (h1 : (w < b))
  (h2 : (b+g < w+a)) : False := by
  omega

private theorem d31 (a b g t0 w : Nat)
  (h0 : (((a+b+t0)) < ((w+t0))+g))
  (h1 : (b+g < w+a))
  (h2 : (w < b)) : False := by
  omega

private theorem d33 (a b g t0 w : Nat)
  (h0 : (w < b))
  (h1 : (((a+b+t0)) < ((w+t0))+g))
  (h2 : (b+g < w+a)) : False := by
  omega

private theorem d35 (a b g t0 w : Nat)
  (h0 : (((a+b+t0)) < ((w+t0))+g))
  (h1 : (b+g < w+a))
  (h2 : (w < b)) : False := by
  omega

private theorem d37 (a b g t0 w : Nat)
  (h0 : (w < b))
  (h1 : (b+g < w+a))
  (h2 : (((a+b+t0)) < ((w+t0))+g)) : False := by
  omega

private theorem d39 (a b g t0 w : Nat)
  (h0 : (((a+b+t0)) < ((w+t0))+g))
  (h1 : (b+g < w+a))
  (h2 : (w < b)) : False := by
  omega

private theorem d27 (a b d g t0 w : Nat)
  (h0 : (w < b))
  (h1 : (b+g < w+a))
  (tree : Walk 9 .banBoth ⟨((a+b+t0)), (b+(a+b+t0)), ((d+t0)), ((w+t0)), g, .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨t2,_,_,c2,_,_,_,t⟩ |
    ⟨t2,_,_,c2,_,_,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d29 a b g t0 w c0 h0 h1
  · exact d31 a b g t0 w c0 h1 h0
  · exact d33 a b g t0 w h0 c2 h1
  · exact d35 a b g t0 w c2 h1 h0
  · exact d37 a b g t0 w h0 h1 c0
  · exact d39 a b g t0 w c0 h1 h0

private theorem d41 (a b g t0 w : Nat)
  (h0 : ((a+b+t0) < (w+t0)+g))
  (h1 : (b+g < w+a))
  (h2 : (w < b)) : False := by
  omega

private theorem d43 (a b d g t0 t1 w : Nat)
  (h0 : (3*(w+t0)+t1+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+t1) < 2*(a+b+t0) ∨ 3*((w+t0)+t1)+2*(d+t0) < 2*(b+(a+b+t0)+g)))
  (h1 : (b+g < w+a))
  (h2 : ((a+b+t0) ≤ t1))
  (h3 : (w < b))
  (h4 : (a ≤ t0))
  (h5 : (0 < g))
  (h6 : (a < b)) : False := by
  omega

private theorem d46 (a b d g t0 w : Nat)
  (h0 : (3*(w+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*(w+t0)+g < 2*(a+b+t0)))
  (h1 : (a < b))
  (h2 : (a ≤ t0))
  (h3 : (b+g < w+a))
  (h4 : ((b+(b+(a+b+t0))) < 2*(((w+t0)+g)))) : False := by
  omega

private theorem d48 (a b d g t0 w : Nat)
  (h0 : (a ≤ t0))
  (h1 : (3*(w+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*(w+t0)+g < 2*(a+b+t0)))
  (h2 : ((b+(b+(a+b+t0))) < 2*(((w+t0)+g))))
  (h3 : (a < b))
  (h4 : (b+g < w+a)) : False := by
  omega

private theorem d50 (a b g t0 w : Nat)
  (h0 : (b+((a+b+t0)) < ((w+t0)+g)))
  (h1 : (((w+t0)+g) < (b+(a+b+t0)))) : False := by
  omega

private theorem d52 (a b d g t0 t2 w : Nat)
  (h0 : (3*((w+t0)+g)+t2+2*((d+t0)) < 2*(b+(b+(a+b+t0))) ∨ 3*(((w+t0)+g)+t2) < 2*(b+(a+b+t0)) ∨ 3*(((w+t0)+g)+t2)+2*((d+t0)) < 2*(b+(b+(a+b+t0))+((a+b+t0)))))
  (h1 : ((b+(a+b+t0)) ≤ t2))
  (h2 : ((b+(a+b+t0)) < 2*((w+t0)+g)))
  (h3 : (a < b))
  (h4 : (w < b))
  (h5 : (b+g < w+a))
  (h6 : (0 < g))
  (h7 : (((a+b+t0)) < ((w+t0)+g) ∨ b+(b+(a+b+t0)) < ((w+t0)+g)+((a+b+t0)))) : False := by
  omega

private theorem d54 (a b g t0 w : Nat)
  (h0 : (b+((a+b+t0)) < ((w+t0)+g)))
  (h1 : (((w+t0)+g) < (b+(a+b+t0)))) : False := by
  omega

private theorem d57 (a b d g t0 t2 w : Nat)
  (h0 : (3*((w+t0)+g)+t2+2*((d+t0)) < 2*(b+(b+(a+b+t0))) ∨ 3*(((w+t0)+g)+t2) < 2*(b+(a+b+t0)) ∨ 3*(((w+t0)+g)+t2)+2*((d+t0)) < 2*(b+(b+(a+b+t0))+((a+b+t0)))))
  (h1 : (b+g < w+a))
  (h2 : (0 < g))
  (h3 : (a < b))
  (h4 : ((b+(a+b+t0))+t2 < ((w+t0)+g)+((a+b+t0))))
  (h5 : (w < b))
  (h6 : ((((b+(a+b+t0)))+(b+(b+(a+b+t0))+t2)) < 2*((((w+t0)+g)+t2)))) : False := by
  omega

private theorem d59 (a b d g t0 t2 w : Nat)
  (h0 : (a < b))
  (h1 : (w < b))
  (h2 : (3*((w+t0)+g)+t2+2*((d+t0)) < 2*(b+(b+(a+b+t0))) ∨ 3*(((w+t0)+g)+t2) < 2*(b+(a+b+t0)) ∨ 3*(((w+t0)+g)+t2)+2*((d+t0)) < 2*(b+(b+(a+b+t0))+((a+b+t0)))))
  (h3 : (0 < g))
  (h4 : ((((b+(a+b+t0)))+(b+(b+(a+b+t0))+t2)) < 2*((((w+t0)+g)+t2))))
  (h5 : ((b+(a+b+t0))+t2 < ((w+t0)+g)+((a+b+t0))))
  (h6 : (b+g < w+a)) : False := by
  omega

private theorem d61 (a b g t0 t2 w : Nat)
  (h0 : (w < b))
  (h1 : (b+g < w+a))
  (h2 : ((b+(a+b+t0))+t2 < ((w+t0)+g)+((a+b+t0))))
  (h3 : (b ≤ t2))
  (h4 : (((b+(a+b+t0)))+(((a+b+t0))+b+t2) < (((w+t0)+g)+t2)))
  (h5 : (a < b))
  (h6 : (0 < g)) : False := by
  omega

private theorem d63 (a b d g t0 t2 t3 w : Nat)
  (h0 : (((w+t0)+g) < (b+(a+b+t0))))
  (h1 : (3*(((w+t0)+g)+t2)+t3+2*(((d+t0))+t2) < 2*(((b+(a+b+t0)))+(b+(b+(a+b+t0))+t2)) ∨ 3*((((w+t0)+g)+t2)+t3) < 2*(b+(b+(a+b+t0))+t2) ∨ 3*((((w+t0)+g)+t2)+t3)+2*(((d+t0))+t2) < 2*(((b+(a+b+t0)))+(b+(b+(a+b+t0))+t2)+(((a+b+t0))+b+t2))))
  (h2 : (a < b))
  (h3 : (b+g < w+a))
  (h4 : ((b+(b+(a+b+t0))+t2) ≤ t3))
  (h5 : ((b+(a+b+t0))+t2 < ((w+t0)+g)+((a+b+t0))))
  (h6 : (w < b))
  (h7 : (0 < g))
  (h8 : ((((a+b+t0))+b+t2) < (((w+t0)+g)+t2) ∨ ((b+(a+b+t0)))+(b+(b+(a+b+t0))+t2) < (((w+t0)+g)+t2)+(((a+b+t0))+b+t2))) : False := by
  omega

private theorem d65 (a b g t0 t2 w : Nat)
  (h0 : (w < b))
  (h1 : (b+g < w+a))
  (h2 : (((b+(a+b+t0)))+(((a+b+t0))+b+t2) < (((w+t0)+g)+t2)))
  (h3 : (a < b))
  (h4 : ((b+(a+b+t0))+t2 < ((w+t0)+g)+((a+b+t0))))
  (h5 : (0 < g))
  (h6 : (b ≤ t2)) : False := by
  omega

private theorem d67 (a b g t0 t2 w : Nat)
  (h0 : (w < b))
  (h1 : (((b+(a+b+t0)))+(((a+b+t0))+b+t2) < (((w+t0)+g)+t2)))
  (h2 : (b+g < w+a))
  (h3 : (a < b))
  (h4 : (0 < g))
  (h5 : (b ≤ t2))
  (h6 : ((b+(a+b+t0))+t2 < ((w+t0)+g)+((a+b+t0)))) : False := by
  omega

private theorem d69 (a b g t0 t2 w : Nat)
  (h0 : (((w+t0)+g) < (b+(a+b+t0))))
  (h1 : ((((a+b+t0))+b+t2) < (((w+t0)+g)+t2))) : False := by
  omega

private theorem d71 (a b g t0 t2 w : Nat)
  (h0 : ((((a+b+t0))+b+t2) < (((w+t0)+g)+t2)))
  (h1 : (((w+t0)+g) < (b+(a+b+t0)))) : False := by
  omega

private theorem d55 (a b d g t0 t2 w : Nat)
  (h0 : (a < b))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (b+g < w+a))
  (h4 : (((w+t0)+g) < (b+(a+b+t0))))
  (h5 : (b ≤ t2))
  (h6 : (3*((w+t0)+g)+t2+2*((d+t0)) < 2*(b+(b+(a+b+t0))) ∨ 3*(((w+t0)+g)+t2) < 2*(b+(a+b+t0)) ∨ 3*(((w+t0)+g)+t2)+2*((d+t0)) < 2*(b+(b+(a+b+t0))+((a+b+t0)))))
  (h7 : ((b+(a+b+t0))+t2 < ((w+t0)+g)+((a+b+t0))))
  (tree : Walk 8 .banBothL ⟨((b+(a+b+t0))), (b+(b+(a+b+t0))+t2), (((d+t0))+t2), (((w+t0)+g)+t2), (((a+b+t0))+b+t2), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t3,c0,c1,_,_,c4,t⟩ |
    ⟨t3,f3,_,_,c2,_,_,_,t⟩ |
    ⟨t3,_,_,_,_,_,_,t⟩ |
    ⟨t3,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨(((b+(a+b+t0)))), (((b+(a+b+t0)))+(b+(b+(a+b+t0))+t2)), ((((d+t0))+t2)), ((((w+t0)+g)+t2)), ((((a+b+t0))+b+t2)), .long⟩ := validOf (m := .banBoth) (n := 7) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d57 a b d g t0 t2 w h6 h3 h2 h0 h7 h1 u4
  · have hh : Valid ⟨((b+(b+(a+b+t0))+t2)), (((b+(a+b+t0)))+(b+(b+(a+b+t0))+t2)), ((((d+t0))+t2)), ((((w+t0)+g)+t2)), ((((a+b+t0))+b+t2)+((b+(a+b+t0)))), .long⟩ := validOf (m := .banBoth) (n := 7) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d59 a b d g t0 t2 w h0 h1 h6 h2 u4 h7 h3
  · exact d61 a b g t0 t2 w h1 h3 h7 h5 c0 h0 h2
  · exact d63 a b d g t0 t2 t3 w h4 c1 h0 h3 c0 h7 h1 h2 c4
  · exact d65 a b g t0 t2 w h1 h3 c2 h0 h7 h2 h5
  · exact t
  · exact t
  · exact d67 a b g t0 t2 w h1 c0 h3 h0 h2 h5 h7
  · exact d69 a b g t0 t2 w h4 c1
  · exact d71 a b g t0 t2 w c1 h4

private theorem d73 (a b g t0 w : Nat)
  (h0 : (((w+t0)+g) < (b+(a+b+t0))))
  (h1 : (b+((a+b+t0)) < ((w+t0)+g))) : False := by
  omega

private theorem d75 (a b g t0 w : Nat)
  (h0 : (b+((a+b+t0)) < ((w+t0)+g)))
  (h1 : (((w+t0)+g) < (b+(a+b+t0)))) : False := by
  omega

private theorem d77 (a b g t0 w : Nat)
  (h0 : (w < b))
  (h1 : (b+g < w+a))
  (h2 : (((a+b+t0)) < ((w+t0)+g))) : False := by
  omega

private theorem d79 (a b g t0 w : Nat)
  (h0 : (((w+t0)+g) < (b+(a+b+t0))))
  (h1 : (((a+b+t0))+b < ((w+t0)+g))) : False := by
  omega

private theorem d44 (a b d g t0 w : Nat)
  (h0 : (a < b))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (a ≤ t0))
  (h4 : (b+g < w+a))
  (h5 : (3*(w+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*(w+t0)+g < 2*(a+b+t0)))
  (tree : Walk 9 .banBoth ⟨b, (b+(a+b+t0)), ((d+t0)), ((w+t0)+g), ((a+b+t0)), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,v4,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t2,c0,c1,_,_,c4,t⟩ |
    ⟨t2,f2,_,_,c2,_,_,_,t⟩ |
    ⟨t2,c0,c1,_,_,_,c5,t⟩ |
    ⟨t2,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · have hh : Valid ⟨b, (b+(b+(a+b+t0))), (((d+t0))), (((w+t0)+g)), (((a+b+t0))), .long⟩ := validOf (m := .banBoth) (n := 8) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d46 a b d g t0 w h5 h0 h3 h4 u4
  · have hh : Valid ⟨((b+(a+b+t0))), (b+(b+(a+b+t0))), (((d+t0))), (((w+t0)+g)), (((a+b+t0))+b), .long⟩ := validOf (m := .banBoth) (n := 8) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d48 a b d g t0 w h3 h5 u4 h0 h4
  · exact d50 a b g t0 w c0 v3
  · exact d52 a b d g t0 t2 w c1 c0 v4 h0 h1 h4 h2 c4
  · exact d54 a b g t0 w c2 v3
  · exact d55 a b d g t0 t2 w h0 h1 h2 h4 v3 c0 c1 c5 t
  · exact d73 a b g t0 w v3 c2
  · exact d75 a b g t0 w c0 v3
  · exact d77 a b g t0 w h1 h4 c1
  · exact d79 a b g t0 w v3 c4

private theorem d81 (a b g t0 w : Nat)
  (h0 : ((a+b+t0) < (w+t0)+g))
  (h1 : (b+g < w+a))
  (h2 : (w < b)) : False := by
  omega

private theorem d83 (a b g t0 w : Nat)
  (h0 : (b+g < w+a))
  (h1 : ((a+b+t0) < (w+t0)+g))
  (h2 : (w < b)) : False := by
  omega

private theorem d22 (a b d g t0 w : Nat)
  (h0 : (a < b))
  (h1 : (w < b))
  (h2 : (a ≤ t0))
  (h3 : (b+g < w+a))
  (tree : Walk 10 .banBothL ⟨b, (a+b+t0), (d+t0), (w+t0), g, .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,v5,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t1,_,_,c2,_,_,t⟩ |
    ⟨t1,f1,c0,c1,_,_,_,_,t⟩ |
    ⟨t1,_,_,_,_,_,_,t⟩ |
    ⟨t1,_,_,_,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d24 a b g t0 w h1 c0 h3
  · exact d26 a b g t0 w c0 h3 h1
  · exact d27 a b d g t0 w h1 h3 t
  · exact d41 a b g t0 w c2 h3 h1
  · exact d43 a b d g t0 t1 w c1 h3 c0 h1 h2 v5 h0
  · exact t
  · exact t
  · exact d44 a b d g t0 w h0 h1 v5 h2 h3 c2 t
  · exact d81 a b g t0 w c0 h3 h1
  · exact d83 a b g t0 w h3 c0 h1

theorem three0 (a b d g w : Nat)

  (tree : Walk 11 .three ⟨a, b, d, w, g, .short⟩) : False := by
  obtain ⟨⟨_,v1,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,c1,_,t⟩ |
    ⟨t0,_,_,_,_,_,_,t⟩ |
    ⟨t0,c0,_,_,c3,_,t⟩ |
    ⟨_,_,_,_,t⟩ |
    ⟨_,_,_,_,_,t⟩
  · exact t
  · exact d1 a b d g w v3 c1 t
  · exact t
  · exact d22 a b d g t0 w v1 v3 c0 c3 t
  · exact t
  · exact t
end Five.Cuts
