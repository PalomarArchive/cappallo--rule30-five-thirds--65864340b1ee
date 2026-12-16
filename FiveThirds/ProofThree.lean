module

public import FiveThirds.Pieces.Chunk0
public import FiveThirds.Pieces.Chunk1
public import FiveThirds.Pieces.Chunk2
public import FiveThirds.Pieces.Chunk3
public import FiveThirds.Pieces.Chunk4
public import FiveThirds.Pieces.Chunk5
public import FiveThirds.Pieces.Chunk6
public import FiveThirds.Pieces.Chunk7
public import FiveThirds.Pieces.Chunk8
public import FiveThirds.Pieces.Chunk9
public import FiveThirds.Pieces.Chunk10
public import FiveThirds.Pieces.Chunk11
public import FiveThirds.Pieces.Chunk12
public import FiveThirds.Pieces.Chunk13
public import FiveThirds.Pieces.Chunk14
public import FiveThirds.Pieces.Chunk15
public import FiveThirds.Pieces.Chunk16
public import FiveThirds.Pieces.Chunk17
public import FiveThirds.Pieces.Chunk18
public import FiveThirds.Pieces.Chunk19
public import FiveThirds.Cuts

@[expose] public section

namespace Five.Cuts
open Elems
set_option maxHeartbeats 20000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
private theorem validOf {n : Nat} {m : Mode} {x : State} (t : Walk n m x) : Valid x := by
  cases n with
  | zero => exact t
  | succ n => exact t.1
private theorem d13 (a b d g t1 w : Nat)
  (h0 : (w < b))
  (h1 : (b+(g+a) < w+(a+b)))
  (tree : Walk 8 .banBoth ⟨((b+(a+b)+t1)), (b+(b+(a+b)+t1)), ((d+t1)), ((w+t1)), (((g+a))), .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨t3,_,_,c2,_,_,_,t⟩ |
    ⟨t3,_,_,c2,_,_,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d15 a b g t1 w h1 c0 h0
  · exact d17 a b g t1 w c0 h1 h0
  · exact d19 a b g t1 w h0 h1 c2
  · exact d21 a b g t1 w h0 c2 h1
  · exact d23 a b g t1 w h0 h1 c0
  · exact d25 a b g t1 w c0 h0 h1


private theorem d32 (a b d g t1 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : ((a+b) ≤ t1))
  (h4 : (b+(g+a) < w+(a+b)))
  (h5 : (b ≤ t2))
  (h6 : (3*(w+t1)+t2+2*(d+t1) < 2*(b+(b+(a+b)+t1)) ∨ 3*((w+t1)+t2) < 2*(b+(a+b)+t1) ∨ 3*((w+t1)+t2)+2*(d+t1) < 2*(b+(b+(a+b)+t1)+((g+a)))))
  (tree : Walk 8 .banBothL ⟨((b+(a+b)+t1)), (b+(b+(a+b)+t1)+t2), ((d+t1)+t2), ((w+t1)+t2), (((g+a))), .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t3,c0,_,_,_,_,c5,t⟩ |
    ⟨t3,_,_,_,_,_,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · have hh : Valid ⟨(((b+(a+b)+t1))), (((b+(a+b)+t1))+(b+(b+(a+b)+t1)+t2)), (((d+t1)+t2)), (((w+t1)+t2)), ((((g+a)))+(b+(b+(a+b)+t1)+t2)), .long⟩ := validOf (m := .banBoth) (n := 7) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d34 a b d g t1 t2 w h3 h1 h2 h4 h0 h6 u4
  · have hh : Valid ⟨((b+(b+(a+b)+t1)+t2)), (((b+(a+b)+t1))+(b+(b+(a+b)+t1)+t2)), (((d+t1)+t2)), (((w+t1)+t2)), ((((g+a)))), .long⟩ := validOf (m := .banBoth) (n := 7) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d36 a b d g t1 t2 w h2 h0 h1 h3 u4 h6 h4
  · exact d38 a b g t1 t2 t3 w h4 h2 h0 c0 h3 h1 c5
  · exact t
  · exact d40 a b d g t1 t2 w c3 h5 h2 h1 h4 h3
  · exact d42 a b d g t1 t2 w h5 c3 h3 h1 h4 h2


private theorem d55 (a b d g t1 t4 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : (b+(g+a) < w+(a+b)))
  (h4 : ((g+a) < w ∨ b+(a+b) < w+(g+a)))
  (h5 : (((w+t1)+((g+a))) < (b+(b+(a+b)+t1))))
  (h6 : (b ≤ t4))
  (h7 : (3*(((w+t1)+((g+a))))+t4+2*(((d+t1))) < 2*(b+(b+(b+(b+(a+b)+t1)))) ∨ 3*((((w+t1)+((g+a))))+t4) < 2*(b+(b+(b+(a+b)+t1))) ∨ 3*((((w+t1)+((g+a))))+t4)+2*(((d+t1))) < 2*(b+(b+(b+(b+(a+b)+t1)))+(((b+(a+b)+t1))))))
  (h8 : ((b+(b+(b+(a+b)+t1)))+t4 < (((w+t1)+((g+a))))+(((b+(a+b)+t1)))))
  (tree : Walk 6 .banBothL ⟨((b+(b+(b+(a+b)+t1)))), (b+(b+(b+(b+(a+b)+t1)))+t4), ((((d+t1)))+t4), ((((w+t1)+((g+a))))+t4), ((((b+(a+b)+t1)))+b+t4), .long⟩) : False := by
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
  · have hh : Valid ⟨(((b+(b+(b+(a+b)+t1))))), (((b+(b+(b+(a+b)+t1))))+(b+(b+(b+(b+(a+b)+t1)))+t4)), (((((d+t1)))+t4)), (((((w+t1)+((g+a))))+t4)), (((((b+(a+b)+t1)))+b+t4)), .long⟩ := validOf (m := .banBoth) (n := 5) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d57 a b d g t1 t4 w h1 h7 h4 h3 h8 h2 h0 u4
  · have hh : Valid ⟨((b+(b+(b+(b+(a+b)+t1)))+t4)), (((b+(b+(b+(a+b)+t1))))+(b+(b+(b+(b+(a+b)+t1)))+t4)), (((((d+t1)))+t4)), (((((w+t1)+((g+a))))+t4)), (((((b+(a+b)+t1)))+b+t4)+((b+(b+(b+(a+b)+t1))))), .long⟩ := validOf (m := .banBoth) (n := 5) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d59 a b d g t1 t4 w h4 h1 h7 h8 h2 u4 h0 h3
  · exact d61 a b g t1 t4 w h2 h8 h1 h6 h3 c0
  · exact d63 a b d g t1 t4 w h7 h8 h0 h2 h3 h1 h5 h4 c4
  · exact d65 a b g t1 t4 w h8 h2 h1 h6 c2 h3
  · exact t
  · exact t
  · exact d67 a b g t1 t4 w h1 c0 h6 h2 h8 h3
  · exact d69 a b g t1 t4 w h5 c1
  · exact d71 a b g t1 t4 w h5 c1


private theorem d44 (a b d g t1 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : (b+(g+a) < w+(a+b)))
  (h4 : ((g+a) < w ∨ b+(a+b) < w+(g+a)))
  (h5 : (3*(w+t1)+((g+a))+2*(d+t1) < 2*(b+(b+(a+b)+t1)) ∨ 3*(w+t1)+((g+a)) < 2*(b+(a+b)+t1)))
  (h6 : (((w+t1)+((g+a))) < (b+(b+(a+b)+t1))))
  (tree : Walk 7 .banBoth ⟨b, (b+(b+(b+(a+b)+t1))), (((d+t1))), (((w+t1)+((g+a)))), (((b+(a+b)+t1))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,v4,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t4,c0,c1,_,_,c4,t⟩ |
    ⟨t4,f4,_,_,c2,_,_,_,t⟩ |
    ⟨t4,c0,c1,_,_,_,c5,t⟩ |
    ⟨t4,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · have hh : Valid ⟨b, (b+(b+(b+(b+(a+b)+t1)))), ((((d+t1)))), ((((w+t1)+((g+a))))), ((((b+(a+b)+t1)))), .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d46 a b d g t1 w h0 h1 h4 h2 h5 h3 u4
  · have hh : Valid ⟨((b+(b+(b+(a+b)+t1)))), (b+(b+(b+(b+(a+b)+t1)))), ((((d+t1)))), ((((w+t1)+((g+a))))), ((((b+(a+b)+t1)))+b), .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d48 a b d g t1 w h0 h1 h4 u4 h2 h5 h3
  · exact d50 a b g t1 w h6 c0
  · exact d52 a b d g t1 t4 w h2 h0 c1 h3 h4 v4 h1 c0 c4
  · exact d54 a b g t1 w h6 c2
  · exact d55 a b d g t1 t4 w h0 h1 h2 h3 h4 h6 c0 c1 c5 t
  · exact d73 a b g t1 w h6 c2
  · exact d75 a b g t1 w c0 h6
  · exact d77 a b g t1 w h1 c1 h3
  · exact d79 a b g t1 w c4 h6


private theorem d80 (a b d g t1 w : Nat)
  (h0 : (w < b))
  (h1 : (b < w+g))
  (h2 : (b+(g+a) < w+(a+b)))
  (h3 : (((w+t1)+((g+a))) < (b+(b+(a+b)+t1))))
  (tree : Walk 7 .banBoth ⟨((b+(b+(a+b)+t1))), (b+(b+(b+(a+b)+t1))), (((d+t1))), (((w+t1)+((g+a)))), (((b+(a+b)+t1))+b), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,v4,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t4,_,_,_,_,c4,t⟩ |
    ⟨t4,f4,_,_,c2,_,_,_,t⟩ |
    ⟨t4,_,_,_,_,c4,_,t⟩ |
    ⟨t4,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d82 a b g t1 w h3 c2 v3
  · exact d84 a b g t1 w v3 c2 h3
  · exact d86 a b g t1 w h2 c0 h1 v4 h0
  · exact d88 a b g t1 w c4 v3 h3
  · exact d90 a b g t1 w v4 h0 h2 c2 h1
  · exact d92 a b g t1 w h3 c4 v3
  · exact d94 a b g t1 w h0 h1 v4 c2 h2
  · exact d96 a b g t1 w h2 v4 c0 h1 h0
  · exact d98 a b g t1 w h3 c1
  · exact d100 a b g t1 w c1 h3


private theorem d107 (a b d g t1 t3 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : ((a+b) ≤ t1))
  (h4 : (b+(g+a) < w+(a+b)))
  (h5 : ((g+a) < w ∨ b+(a+b) < w+(g+a)))
  (h6 : (3*(w+t1)+((g+a))+2*(d+t1) < 2*(b+(b+(a+b)+t1)) ∨ 3*(w+t1)+((g+a)) < 2*(b+(a+b)+t1)))
  (h7 : (((w+t1)+((g+a))) < (b+(b+(a+b)+t1))))
  (h8 : ((b+(b+(a+b)+t1))+t3 < ((w+t1)+((g+a)))+((b+(a+b)+t1))))
  (tree : Walk 7 .banBothL ⟨((b+(b+(a+b)+t1))), (b+(b+(b+(a+b)+t1))+t3), (((d+t1))+t3), (((w+t1)+((g+a)))+t3), (((b+(a+b)+t1))+b+t3), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t4,_,_,_,_,c4,t⟩ |
    ⟨t4,f4,_,_,c2,_,_,_,t⟩ |
    ⟨t4,_,_,_,_,_,_,t⟩ |
    ⟨t4,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨(((b+(b+(a+b)+t1)))), (((b+(b+(a+b)+t1)))+(b+(b+(b+(a+b)+t1))+t3)), ((((d+t1))+t3)), ((((w+t1)+((g+a)))+t3)), ((((b+(a+b)+t1))+b+t3)), .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d109 a b d g t1 t3 w h5 h8 h1 h4 h2 h6 h0 u4
  · have hh : Valid ⟨((b+(b+(b+(a+b)+t1))+t3)), (((b+(b+(a+b)+t1)))+(b+(b+(b+(a+b)+t1))+t3)), ((((d+t1))+t3)), ((((w+t1)+((g+a)))+t3)), ((((b+(a+b)+t1))+b+t3)+((b+(b+(a+b)+t1)))), .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d111 a b d g t1 t3 w h0 h4 u4 h1 h6 h2 h8 h5
  · exact d113 a b g t1 t3 w h2 h0 h4 h3 h1 c0
  · exact d115 a b d g t1 t3 w h7 h0 h6 h4 h2 h1 h8 h5 c4
  · exact d117 a b g t1 t3 w h3 h4 h1 h0 c2 h2
  · exact t
  · exact t
  · exact d119 a b g t1 t3 w h3 h1 h2 h0 h4 c0
  · exact d121 a b g t1 t3 w h7 c1
  · exact d123 a b g t1 t3 w c1 h7


private theorem d43 (a b d g t1 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : ((a+b) ≤ t1))
  (h4 : (b+(g+a) < w+(a+b)))
  (h5 : ((g+a) < w ∨ b+(a+b) < w+(g+a)))
  (h6 : (3*(w+t1)+((g+a))+2*(d+t1) < 2*(b+(b+(a+b)+t1)) ∨ 3*(w+t1)+((g+a)) < 2*(b+(a+b)+t1)))
  (tree : Walk 8 .banBoth ⟨b, (b+(b+(a+b)+t1)), ((d+t1)), ((w+t1)+((g+a))), ((b+(a+b)+t1)), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t3,c0,c1,_,_,_,t⟩ |
    ⟨t3,f3,_,_,c2,_,_,_,t⟩ |
    ⟨t3,_,_,_,_,_,c5,t⟩ |
    ⟨t3,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · exact d44 a b d g t1 w h0 h1 h2 h4 h5 h6 v3 t
  · exact d80 a b d g t1 w h1 h2 h4 v3 t
  · exact d102 a b g t1 w v3 c0
  · exact d104 a b d g t1 t3 w c0 h0 h3 h4 c1 h1 h2
  · exact d106 a b g t1 w c2 v3
  · exact d107 a b d g t1 t3 w h0 h1 h2 h3 h4 h5 h6 v3 c5 t
  · exact d125 a b g t1 w c2 v3
  · exact d127 a b g t1 w c0 v3
  · exact d129 a b g t1 w c1 h4 h1
  · exact d131 a b g t1 w v3 c4


private theorem d8 (a b d g t1 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : ((a+b) ≤ t1))
  (h4 : (b+(g+a) < w+(a+b)))
  (h5 : ((g+a) < w ∨ b+(a+b) < w+(g+a)))
  (tree : Walk 9 .banBoth ⟨b, (b+(a+b)+t1), (d+t1), (w+t1), ((g+a)), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t2,_,_,c2,_,_,t⟩ |
    ⟨t2,f2,c0,c1,_,_,_,_,t⟩ |
    ⟨t2,_,_,c2,_,_,_,t⟩ |
    ⟨t2,c0,c1,_,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d10 a b g t1 w h1 h4 c0
  · exact d12 a b g t1 w h4 c0 h1
  · exact d13 a b d g t1 w h1 h4 t
  · exact d27 a b g t1 w c2 h1 h4
  · exact d29 a b d g t1 t2 w h2 h4 h1 h0 c0 c1 h3
  · exact d31 a b g t1 w h4 h1 c2
  · exact d32 a b d g t1 t2 w h0 h1 h2 h3 h4 c0 c1 t
  · exact d43 a b d g t1 w h0 h1 h2 h3 h4 h5 c2 t
  · exact d133 a b g t1 w h4 c0 h1
  · exact d135 a b g t1 w c0 h1 h4


private theorem d158 (a b d g t3 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : ((g+a) < w))
  (h4 : ((((a+b))) ≤ t3))
  (h5 : (3*((w+(g+a)+b))+t3+2*((d+b)) < 2*((((a+b)))+(((a+b))+(b+(a+b)+b))) ∨ 3*(((w+(g+a)+b))+t3) < 2*(((a+b))+(b+(a+b)+b)) ∨ 3*(((w+(g+a)+b))+t3)+2*((d+b)) < 2*((((a+b)))+(((a+b))+(b+(a+b)+b))+b)))
  (tree : Walk 7 .banBothL ⟨((((a+b))+(b+(a+b)+b))), ((((a+b)))+(((a+b))+(b+(a+b)+b))+t3), (((d+b))+t3), (((w+(g+a)+b))+t3), b, .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t4,c0,_,_,_,_,c5,t⟩ |
    ⟨t4,_,_,_,_,_,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · have hh : Valid ⟨(((((a+b))+(b+(a+b)+b)))), (((((a+b))+(b+(a+b)+b)))+((((a+b)))+(((a+b))+(b+(a+b)+b))+t3)), ((((d+b))+t3)), ((((w+(g+a)+b))+t3)), (b+((((a+b)))+(((a+b))+(b+(a+b)+b))+t3)), .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d160 a b d g t3 w h3 h1 h0 h2 h5 u4
  · have hh : Valid ⟨(((((a+b)))+(((a+b))+(b+(a+b)+b))+t3)), (((((a+b))+(b+(a+b)+b)))+((((a+b)))+(((a+b))+(b+(a+b)+b))+t3)), ((((d+b))+t3)), ((((w+(g+a)+b))+t3)), b, .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d162 a b d g t3 w h5 h1 h3 h0 h2 u4
  · exact d164 a b g t3 t4 w h0 h2 c0 h3 h1 c5
  · exact t
  · exact d166 a b d g t3 w c3 h4 h2
  · exact d168 a b d g t3 w c3 h2 h4


private theorem d181 (a b d g t5 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : ((g+a) < w))
  (h3 : ((((w+(g+a)+b))+b) < ((((a+b)))+(((a+b))+(b+(a+b)+b)))))
  (h4 : ((((((a+b))))) ≤ t5))
  (h5 : ((((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b))))+t5 < ((((w+(g+a)+b))+b))+(((((a+b))+(b+(a+b)+b))))))
  (tree : Walk 5 .banBothL ⟨((((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b))))), ((((((a+b)))))+(((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b))))+t5), (((((d+b))))+t5), (((((w+(g+a)+b))+b))+t5), ((((((a+b))+(b+(a+b)+b))))+(((((a+b)))))+t5), .long⟩) : False := by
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
  · exact d183 a b g t5 w h5 h2 h0 h3 h1 h4 c2
  · exact d185 a b g t5 w h4 h0 h3 h1 c2 h2 h5
  · exact d187 a b g t5 w h2 h5 c0 h1 h0 h4
  · exact d189 a b g t5 w h0 h5 h1 h2 h4 h3 c4
  · exact d191 a b g t5 w h1 h0 c2 h2 h5 h4
  · exact t
  · exact t
  · exact d193 a b g t5 w h4 h5 h2 h1 h0 c0
  · exact d195 a b g t5 w h3 c1
  · exact d197 a b g t5 w c1 h3


private theorem d170 (a b d g w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : ((g+a) < w))
  (h3 : (3*((w+(g+a)+b))+b+2*((d+b)) < 2*((((a+b)))+(((a+b))+(b+(a+b)+b))) ∨ 3*((w+(g+a)+b))+b < 2*(((a+b))+(b+(a+b)+b))))
  (h4 : ((((w+(g+a)+b))+b) < ((((a+b)))+(((a+b))+(b+(a+b)+b)))))
  (tree : Walk 6 .banBoth ⟨(((((a+b))))), (((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))), ((((d+b)))), ((((w+(g+a)+b))+b)), (((((a+b))+(b+(a+b)+b)))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,v4,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t5,c0,c1,_,_,_,t⟩ |
    ⟨t5,f5,_,_,c2,_,_,_,t⟩ |
    ⟨t5,c0,_,_,_,_,c5,t⟩ |
    ⟨t5,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · have hh : Valid ⟨((((((a+b)))))), ((((((a+b)))))+(((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b))))), (((((d+b))))), (((((w+(g+a)+b))+b))), ((((((a+b))+(b+(a+b)+b))))), .long⟩ := validOf (m := .banBoth) (n := 5) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d172 a b d g w h0 h3 h1 h2 u4
  · have hh : Valid ⟨((((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b))))), ((((((a+b)))))+(((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b))))), (((((d+b))))), (((((w+(g+a)+b))+b))), ((((((a+b))+(b+(a+b)+b))))+(((((a+b)))))), .long⟩ := validOf (m := .banBoth) (n := 5) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d174 a b d g w h1 u4 h0 h3 h2
  · exact d176 a b g w c0 h4
  · exact d178 a b d g t5 w c0 c1 h0 h2 h1 v4
  · exact d180 a b g w h4 c2
  · exact d181 a b d g t5 w h0 h1 h2 h4 c0 c5 t
  · exact d199 a b g w c2 h4
  · exact d201 a b g w h4 c0
  · exact d203 a b g w h1 h0 h2 c1
  · exact d205 a b g w c4 h4


private theorem d206 (a b d g w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : ((g+a) < w))
  (h3 : ((((w+(g+a)+b))+b) < ((((a+b)))+(((a+b))+(b+(a+b)+b)))))
  (tree : Walk 6 .banBoth ⟨(((((a+b)))+(((a+b))+(b+(a+b)+b)))), (((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))), ((((d+b)))), ((((w+(g+a)+b))+b)), (((((a+b))+(b+(a+b)+b)))+((((a+b))))), .long⟩) : False := by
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
  · exact d208 a b g w v3 h3 c2
  · exact d210 a b g w h3 c2 v3
  · exact d212 a b g w h0 c0 v4 h1 h2
  · exact d214 a b g w c4 v3 h3
  · exact d216 a b g w h1 c2 h0 h2 v4
  · exact d218 a b g w v3 c4 h3
  · exact d220 a b g w h2 h0 h1 v4 c2
  · exact d222 a b g w h1 h2 h0 c0 v4
  · exact d224 a b g w h3 c1
  · exact d226 a b g w h3 c1


private theorem d233 (a b d g t4 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : ((g+a) < w))
  (h4 : ((((w+(g+a)+b))+b) < ((((a+b)))+(((a+b))+(b+(a+b)+b)))))
  (h5 : (((((a+b)))+(((a+b))+(b+(a+b)+b)))+t4 < (((w+(g+a)+b))+b)+((((a+b))+(b+(a+b)+b)))))
  (tree : Walk 6 .banBothL ⟨(((((a+b)))+(((a+b))+(b+(a+b)+b)))), (((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))+t4), ((((d+b)))+t4), ((((w+(g+a)+b))+b)+t4), (((((a+b))+(b+(a+b)+b)))+((((a+b))))+t4), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t5,c0,c1,_,_,c4,t⟩ |
    ⟨t5,f5,_,_,c2,_,_,_,t⟩ |
    ⟨t5,_,_,_,_,_,_,t⟩ |
    ⟨t5,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨((((((a+b)))+(((a+b))+(b+(a+b)+b))))), ((((((a+b)))+(((a+b))+(b+(a+b)+b))))+(((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))+t4)), (((((d+b)))+t4)), (((((w+(g+a)+b))+b)+t4)), ((((((a+b))+(b+(a+b)+b)))+((((a+b))))+t4)), .long⟩ := validOf (m := .banBoth) (n := 5) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d235 a b g t4 w h1 h5 h3 h0 u4
  · have hh : Valid ⟨((((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))+t4)), ((((((a+b)))+(((a+b))+(b+(a+b)+b))))+(((((a+b))))+((((a+b)))+(((a+b))+(b+(a+b)+b)))+t4)), (((((d+b)))+t4)), (((((w+(g+a)+b))+b)+t4)), ((((((a+b))+(b+(a+b)+b)))+((((a+b))))+t4)+(((((a+b)))+(((a+b))+(b+(a+b)+b))))), .long⟩ := validOf (m := .banBoth) (n := 5) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d237 a b g t4 w h5 h3 u4 h0 h1
  · exact d239 a b g t4 w h0 h3 h2 h1 c0
  · exact d241 a b d g t4 t5 w h5 h1 c0 h4 c1 h3 h0 c4
  · exact d243 a b g t4 w h3 h1 c2 h2 h0
  · exact t
  · exact t
  · exact d245 a b g t4 w c0 h1 h0 h2 h3
  · exact d247 a b g t4 w h4 c1
  · exact d249 a b g t4 w c1 h4


private theorem d169 (a b d g w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : ((g+a) < w))
  (h4 : (3*((w+(g+a)+b))+b+2*((d+b)) < 2*((((a+b)))+(((a+b))+(b+(a+b)+b))) ∨ 3*((w+(g+a)+b))+b < 2*(((a+b))+(b+(a+b)+b))))
  (tree : Walk 7 .banBoth ⟨((((a+b)))), ((((a+b)))+(((a+b))+(b+(a+b)+b))), (((d+b))), (((w+(g+a)+b))+b), ((((a+b))+(b+(a+b)+b))), .long⟩) : False := by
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
  · exact d170 a b d g w h0 h1 h3 h4 v3 t
  · exact d206 a b d g w h0 h1 h3 v3 t
  · exact d228 a b g w c0 v3
  · exact d230 a b d g t4 w h0 h1 c1 h2 c0 h3
  · exact d232 a b g w v3 c2
  · exact d233 a b d g t4 w h0 h1 h2 h3 v3 c5 t
  · exact d251 a b g w v3 c2
  · exact d253 a b g w c0 v3
  · exact d255 a b g w h0 c1 h3 h1
  · exact d257 a b g w v3 c4


private theorem d145 (a b d g w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : ((g+a) < w))
  (h4 : (3*w+b+(g+a)+2*d < 2*(b+(a+b)) ∨ 3*(w+b)+(g+a) < 2*(a+b)))
  (tree : Walk 8 .banBoth ⟨(((a+b))), (((a+b))+(b+(a+b)+b)), ((d+b)), ((w+(g+a)+b)), b, .long⟩) : False := by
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
  · exact d147 a b g w h3 h0 h1 c0
  · exact d149 a b g w h1 h3 c0 h0
  · have hh : Valid ⟨((((a+b))+(b+(a+b)+b))), ((((a+b)))+(((a+b))+(b+(a+b)+b))), (((d+b))), (((w+(g+a)+b))), b, .short⟩ := validOf (m := .banBoth) (n := 7) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d151 a b d g w h3 h4 h1 h0 u4
  · exact d153 a b g w h3 c2 h1 h0
  · exact d155 a b d g t3 w c1 h0 c0 h1 h2 h3
  · exact d157 a b g w h3 h0 c2 h1
  · exact d158 a b d g t3 w h0 h1 h2 h3 c0 c1 t
  · exact d169 a b d g w h0 h1 h2 h3 c2 t
  · exact d259 a b g w h0 c0 h1 h3
  · exact d261 a b g w h3 h0 c0 h1


private theorem d144 (a b d g w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : ((g+a) < w))
  (h4 : (3*w+b+(g+a)+2*d < 2*(b+(a+b)) ∨ 3*(w+b)+(g+a) < 2*(a+b)))
  (tree : Walk 9 .banBothV ⟨((a+b)), (b+(a+b)+b), (d+b), (w+(g+a)+b), b, .forced⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t2,c0,c1,_,_,_,t⟩ |
    ⟨t2,c0,_,_,_,_,c5,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · exact d145 a b d g w h0 h1 h2 h3 h4 t
  · exact t
  · exact d263 a b d g t2 w h1 h0 c1 h2 c0 h3
  · exact d265 a b g t2 w h3 c0 c5 h0 h1
  · exact d267 a b d g w h0 h1 h3 c3 h2
  · exact d269 a b d g w c3 h1 h3 h2 h0


private theorem d1 (a b d g w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (tree : Walk 10 .banBoth ⟨b, (a+b), d, w, (g+a), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t1,c0,_,_,c3,c4,t⟩ |
    ⟨t1,f1,_,_,c2,_,_,_,t⟩ |
    ⟨t1,c0,_,_,c3,_,c5,t⟩ |
    ⟨t1,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,c3,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · have hh : Valid ⟨b, (b+(a+b)), d, w, ((g+a)), .long⟩ := validOf (m := .banBoth) (n := 9) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d3 a b w h1 h0 u4
  · have hh : Valid ⟨((a+b)), (b+(a+b)), d, w, ((g+a)+b), .long⟩ := validOf (m := .banBoth) (n := 9) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d5 a b w h0 h1 u4
  · exact d7 a b g w c0 h2 h0 h1
  · exact d8 a b d g t1 w h0 h1 h2 c0 c3 c4 t
  · exact d137 a b g w h0 c2 h1 h2
  · exact d139 a b g t1 w c3 c5 h1 c0
  · exact d141 a b g w h1 c2 h0 h2
  · exact d143 a b g w c0 h0 h2 h1
  · exact d144 a b d g w h0 h1 h2 c1 c3 t
  · exact d271 a b g w h0 h2 c4 h1


private theorem d284 (a b d g t1 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (tree : Walk 8 .banBoth ⟨((b+(a+b)+t1)), (((a+b))+(b+(a+b)+t1)), ((d+t1)), ((w+t1)), g, .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨t3,_,_,c2,_,_,_,t⟩ |
    ⟨t3,_,_,c2,_,_,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d286 a b g t1 w h1 h0 h2 c0
  · exact d288 a b g t1 w h2 h1 h0 c0
  · exact d290 a b g t1 w c2 h2 h1 h0
  · exact d292 a b g t1 w h2 h1 h0 c2
  · exact d294 a b g t1 w h2 c0 h1 h0
  · exact d296 a b g t1 w h2 h1 h0 c0


private theorem d312 (a b d g t1 t3 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : (b < w+g))
  (h4 : (((w+t1)+g) < (((a+b))+(b+(a+b)+t1))))
  (h5 : ((((a+b))) ≤ t3))
  (h6 : (3*((w+t1)+g)+t3+2*((d+t1)) < 2*((((a+b)))+(((a+b))+(b+(a+b)+t1))) ∨ 3*(((w+t1)+g)+t3) < 2*(((a+b))+(b+(a+b)+t1)) ∨ 3*(((w+t1)+g)+t3)+2*((d+t1)) < 2*((((a+b)))+(((a+b))+(b+(a+b)+t1))+((b+(a+b)+t1)))))
  (h7 : ((((a+b))+(b+(a+b)+t1))+t3 < ((w+t1)+g)+((b+(a+b)+t1))))
  (tree : Walk 7 .banBothL ⟨((((a+b))+(b+(a+b)+t1))), ((((a+b)))+(((a+b))+(b+(a+b)+t1))+t3), (((d+t1))+t3), (((w+t1)+g)+t3), (((b+(a+b)+t1))+(((a+b)))+t3), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t4,c0,c1,_,_,c4,t⟩ |
    ⟨t4,f4,_,_,c2,_,_,_,t⟩ |
    ⟨t4,_,_,_,_,_,_,t⟩ |
    ⟨t4,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨(((((a+b))+(b+(a+b)+t1)))), (((((a+b))+(b+(a+b)+t1)))+((((a+b)))+(((a+b))+(b+(a+b)+t1))+t3)), ((((d+t1))+t3)), ((((w+t1)+g)+t3)), ((((b+(a+b)+t1))+(((a+b)))+t3)), .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d314 a b d g t1 t3 w h7 h2 h1 h6 h0 h3 u4
  · have hh : Valid ⟨(((((a+b)))+(((a+b))+(b+(a+b)+t1))+t3)), (((((a+b))+(b+(a+b)+t1)))+((((a+b)))+(((a+b))+(b+(a+b)+t1))+t3)), ((((d+t1))+t3)), ((((w+t1)+g)+t3)), ((((b+(a+b)+t1))+(((a+b)))+t3)+((((a+b))+(b+(a+b)+t1)))), .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d316 a b d g t1 t3 w h2 u4 h1 h6 h7 h0 h3
  · exact d318 a b g t1 t3 w h2 h0 h7 c0 h3 h5 h1
  · exact d320 a b d g t1 t3 t4 w h2 c1 h7 c0 h0 h4 h3 h1 c4
  · exact d322 a b g t1 t3 w h2 h3 c2 h1 h5 h0 h7
  · exact t
  · exact t
  · exact d324 a b g t1 t3 w c0 h3 h5 h2 h1 h0 h7
  · exact d326 a b g t1 t3 w c1 h4
  · exact d328 a b g t1 t3 w h4 c1


private theorem d301 (a b d g t1 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : (b ≤ t1))
  (h4 : (b < w+g))
  (h5 : (3*(w+t1)+g+2*(d+t1) < 2*(((a+b))+(b+(a+b)+t1)) ∨ 3*(w+t1)+g < 2*(b+(a+b)+t1)))
  (tree : Walk 8 .banBoth ⟨(((a+b))), (((a+b))+(b+(a+b)+t1)), ((d+t1)), ((w+t1)+g), ((b+(a+b)+t1)), .long⟩) : False := by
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
  · have hh : Valid ⟨((((a+b)))), ((((a+b)))+(((a+b))+(b+(a+b)+t1))), (((d+t1))), (((w+t1)+g)), (((b+(a+b)+t1))), .long⟩ := validOf (m := .banBoth) (n := 7) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d303 a b d g t1 w h5 h2 u4 h3 h0
  · have hh : Valid ⟨((((a+b))+(b+(a+b)+t1))), ((((a+b)))+(((a+b))+(b+(a+b)+t1))), (((d+t1))), (((w+t1)+g)), (((b+(a+b)+t1))+(((a+b)))), .long⟩ := validOf (m := .banBoth) (n := 7) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d305 a b d g t1 w h5 h2 h3 h0 u4
  · exact d307 a b g t1 w c0 v3
  · exact d309 a b d g t1 t3 w h1 h2 h4 h0 c1 v4 c0 c4
  · exact d311 a b g t1 w v3 c2
  · exact d312 a b d g t1 t3 w h0 h1 h2 h4 v3 c0 c1 c5 t
  · exact d330 a b g t1 w c2 v3
  · exact d332 a b g t1 w c0 v3
  · exact d334 a b g t1 w h2 h1 c1 h0
  · exact d336 a b g t1 w c4 v3


private theorem d279 (a b d g t1 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : (b ≤ t1))
  (h4 : (b < w+g))
  (tree : Walk 9 .banBothL ⟨((a+b)), (b+(a+b)+t1), (d+t1), (w+t1), g, .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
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
  · exact d281 a b g t1 w c0 h1 h2 h0
  · exact d283 a b g t1 w h2 h1 h0 c0
  · exact d284 a b d g t1 w h0 h1 h2 t
  · exact d298 a b g t1 w h1 h2 h0 c2
  · exact d300 a b d g t1 t2 w h3 c0 h2 h1 h0 h4 c1
  · exact t
  · exact t
  · exact d301 a b d g t1 w h0 h1 h2 h3 h4 c2 t
  · exact d338 a b g t1 w c0 h2 h1 h0
  · exact d340 a b g t1 w h0 c0 h2 h1


private theorem d355 (a b d g t3 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : (b < w+g))
  (h4 : (b ≤ t3))
  (h5 : (3*((w+g+(a+b)))+t3+2*((d+(a+b))) < 2*(b+(b+(b+(a+b)+(a+b)))) ∨ 3*(((w+g+(a+b)))+t3) < 2*(b+(b+(a+b)+(a+b))) ∨ 3*(((w+g+(a+b)))+t3)+2*((d+(a+b))) < 2*(b+(b+(b+(a+b)+(a+b)))+(((a+b))))))
  (tree : Walk 7 .banBothL ⟨((b+(b+(a+b)+(a+b)))), (b+(b+(b+(a+b)+(a+b)))+t3), (((d+(a+b)))+t3), (((w+g+(a+b)))+t3), ((((a+b)))), .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t4,c0,_,_,_,_,c5,t⟩ |
    ⟨t4,_,_,_,_,_,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · have hh : Valid ⟨(((b+(b+(a+b)+(a+b))))), (((b+(b+(a+b)+(a+b))))+(b+(b+(b+(a+b)+(a+b)))+t3)), ((((d+(a+b)))+t3)), ((((w+g+(a+b)))+t3)), (((((a+b))))+(b+(b+(b+(a+b)+(a+b)))+t3)), .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d357 a b d g t3 w h0 h1 h5 h2 h3 u4
  · have hh : Valid ⟨((b+(b+(b+(a+b)+(a+b)))+t3)), (((b+(b+(a+b)+(a+b))))+(b+(b+(b+(a+b)+(a+b)))+t3)), ((((d+(a+b)))+t3)), ((((w+g+(a+b)))+t3)), (((((a+b))))), .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d359 a b d g t3 w h0 u4 h5 h1 h2 h3
  · exact d361 a b g t3 t4 w h0 h1 c0 h2 h3 c5
  · exact t
  · exact d363 a b d g t3 w h4 h3 c3
  · exact d365 a b d g t3 w h4 c3 h3


private theorem d379 (a b d g t6 w : Nat)
  (h0 : (w < b))
  (h1 : (a+g < w))
  (h2 : (b < w+g))
  (h3 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b))))))
  (h4 : (b ≤ t6))
  (h5 : ((b+(b+(b+(b+(b+(a+b)+(a+b))))))+t6 < (((((w+g+(a+b)))+(((a+b))))))+((((b+(b+(a+b)+(a+b))))))))
  (tree : Walk 4 .banBothL ⟨((b+(b+(b+(b+(b+(a+b)+(a+b))))))), (b+(b+(b+(b+(b+(b+(a+b)+(a+b))))))+t6), ((((((d+(a+b))))))+t6), ((((((w+g+(a+b)))+(((a+b))))))+t6), (((((b+(b+(a+b)+(a+b))))))+b+t6), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t7,_,_,_,_,c4,t⟩ |
    ⟨t7,f7,_,_,c2,_,_,_,t⟩ |
    ⟨t7,_,_,_,_,_,_,t⟩ |
    ⟨t7,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d381 a b g t6 w h3 h5 h2 h1 h0 h4 c2
  · exact d383 a b g t6 w h2 h4 c2 h0 h3 h5 h1
  · exact d385 a b g t6 w c0 h0 h2 h4 h5 h1
  · exact d387 a b g t6 w h2 h0 h3 h1 h5 h4 c4
  · exact d389 a b g t6 w h2 h0 h5 h4 c2 h1
  · exact t
  · exact t
  · exact d391 a b g t6 w h4 h0 h1 h2 h5 c0
  · exact d393 a b g t6 w h3 c1
  · exact d395 a b g t6 w c1 h3


private theorem d368 (a b d g w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : (b < w+g))
  (h4 : (3*w+(a+b)+g+2*d < 2*(b+(a+b)) ∨ 3*(w+(a+b))+g < 2*(a+b)))
  (h5 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b))))))
  (tree : Walk 5 .banBoth ⟨b, (b+(b+(b+(b+(b+(a+b)+(a+b)))))), (((((d+(a+b)))))), (((((w+g+(a+b)))+(((a+b)))))), ((((b+(b+(a+b)+(a+b)))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,v4,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t6,c0,c1,_,_,_,t⟩ |
    ⟨t6,f6,_,_,c2,_,_,_,t⟩ |
    ⟨t6,c0,_,_,_,_,c5,t⟩ |
    ⟨t6,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · have hh : Valid ⟨b, (b+(b+(b+(b+(b+(b+(a+b)+(a+b))))))), ((((((d+(a+b))))))), ((((((w+g+(a+b)))+(((a+b))))))), (((((b+(b+(a+b)+(a+b))))))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d370 a b g w h2 h1 u4
  · have hh : Valid ⟨((b+(b+(b+(b+(b+(a+b)+(a+b))))))), (b+(b+(b+(b+(b+(b+(a+b)+(a+b))))))), ((((((d+(a+b))))))), ((((((w+g+(a+b)))+(((a+b))))))), (((((b+(b+(a+b)+(a+b))))))+b), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d372 a b g w h1 u4 h2
  · exact d374 a b g w c0 h5
  · exact d376 a b d g t6 w v4 c1 h4 c0 h1 h2
  · exact d378 a b g w c2 h5
  · exact d379 a b d g t6 w h1 h2 h3 h5 c0 c5 t
  · exact d397 a b g w h5 c2
  · exact d399 a b g w h5 c0
  · exact d401 a b g w h2 h0 h1 c1
  · exact d403 a b g w h5 c4


private theorem d404 (a b d g w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : (3*w+(a+b)+g+2*d < 2*(b+(a+b)) ∨ 3*(w+(a+b))+g < 2*(a+b)))
  (h4 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b))))))
  (tree : Walk 5 .banBoth ⟨((b+(b+(b+(b+(a+b)+(a+b)))))), (b+(b+(b+(b+(b+(a+b)+(a+b)))))), (((((d+(a+b)))))), (((((w+g+(a+b)))+(((a+b)))))), ((((b+(b+(a+b)+(a+b)))))+b), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,v4,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,c1,_,t⟩ |
    ⟨_,c1,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t6,_,_,_,c3,_,t⟩ |
    ⟨t6,f6,_,_,c2,_,_,_,t⟩ |
    ⟨t6,_,_,_,c3,_,_,t⟩ |
    ⟨t6,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d406 a b g w h2 c1 h0 h1
  · exact d408 a b g w h0 h1 c1 h2
  · exact d410 a b d g w c0 h3 h2 v4 h1
  · exact d412 a b g w c3 h2 h0 h1
  · exact d414 a b d g w v4 c2 h3 h2 h1
  · exact d416 a b g w h1 h0 h2 c3
  · exact d418 a b d g w v4 h1 c2 h3 h2
  · exact d420 a b d g w h3 v4 h2 h1 c0
  · exact d422 a b g w c1 h4
  · exact d424 a b g w h4 c1


private theorem d431 (a b d g t5 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : (b < w+g))
  (h4 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b))))))
  (h5 : ((b+(b+(b+(b+(a+b)+(a+b)))))+t5 < ((((w+g+(a+b)))+(((a+b)))))+(((b+(b+(a+b)+(a+b)))))))
  (tree : Walk 5 .banBothL ⟨((b+(b+(b+(b+(a+b)+(a+b)))))), (b+(b+(b+(b+(b+(a+b)+(a+b)))))+t5), (((((d+(a+b)))))+t5), (((((w+g+(a+b)))+(((a+b)))))+t5), ((((b+(b+(a+b)+(a+b)))))+b+t5), .long⟩) : False := by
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
  · exact d433 a b g t5 w h1 h4 h5 h2 h0 h3 c2
  · exact d435 a b g t5 w h4 h3 h0 h2 h1 c2 h5
  · exact d437 a b g t5 w h0 h2 c0 h3 h1
  · exact d439 a b g t5 w h5 h0 h3 h2 h4 h1 c4
  · exact d441 a b g t5 w h1 c2 h0 h2 h3
  · exact t
  · exact t
  · exact d443 a b g t5 w h1 h3 h0 c0 h2
  · exact d445 a b g t5 w h4 c1
  · exact d447 a b g t5 w c1 h4


private theorem d367 (a b d g w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : (b < w+g))
  (h4 : (3*w+(a+b)+g+2*d < 2*(b+(a+b)) ∨ 3*(w+(a+b))+g < 2*(a+b)))
  (h5 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b))))))
  (tree : Walk 6 .banBoth ⟨b, (b+(b+(b+(b+(a+b)+(a+b))))), ((((d+(a+b))))), ((((w+g+(a+b)))+(((a+b))))), (((b+(b+(a+b)+(a+b))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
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
  · exact d368 a b d g w h0 h1 h2 h3 h4 h5 t
  · exact d404 a b d g w h0 h1 h2 h4 h5 t
  · exact d426 a b g w h5 c0
  · exact d428 a b d g t5 w h3 c1 h1 h0 c0 h2
  · exact d430 a b g w h5 c2
  · exact d431 a b d g t5 w h0 h1 h2 h3 h5 c5 t
  · exact d449 a b g w c2 h5
  · exact d451 a b g w h5 c0
  · exact d453 a b g w h0 h1 h2 c1
  · exact d455 a b g w h5 c4


private theorem d456 (a b d g w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : (b < w+g))
  (h4 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b))))))
  (tree : Walk 6 .banBoth ⟨((b+(b+(b+(a+b)+(a+b))))), (b+(b+(b+(b+(a+b)+(a+b))))), ((((d+(a+b))))), ((((w+g+(a+b)))+(((a+b))))), (((b+(b+(a+b)+(a+b))))+b), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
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
  · exact d458 a b g w c2 h4 v3
  · exact d460 a b g w v3 c2 h4
  · exact d462 a b g w h3 h2 c0 h0 h1
  · exact d464 a b g w c4 h4 v3
  · exact d466 a b g w h1 c2 h0 h2 h3
  · exact d468 a b g w c4 v3 h4
  · exact d470 a b g w c2 h0 h1 h3 h2
  · exact d472 a b g w h2 h3 h0 c0 h1
  · exact d474 a b g w c1 h4
  · exact d476 a b g w h4 c1


private theorem d483 (a b d g t4 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : (b < w+g))
  (h4 : (3*w+(a+b)+g+2*d < 2*(b+(a+b)) ∨ 3*(w+(a+b))+g < 2*(a+b)))
  (h5 : ((((w+g+(a+b)))+(((a+b)))) < (b+(b+(b+(a+b)+(a+b))))))
  (h6 : ((b+(b+(b+(a+b)+(a+b))))+t4 < (((w+g+(a+b)))+(((a+b))))+((b+(b+(a+b)+(a+b))))))
  (tree : Walk 6 .banBothL ⟨((b+(b+(b+(a+b)+(a+b))))), (b+(b+(b+(b+(a+b)+(a+b))))+t4), ((((d+(a+b))))+t4), ((((w+g+(a+b)))+(((a+b))))+t4), (((b+(b+(a+b)+(a+b))))+b+t4), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t5,c0,c1,_,_,c4,t⟩ |
    ⟨t5,f5,_,_,c2,_,_,_,t⟩ |
    ⟨t5,_,_,_,_,_,_,t⟩ |
    ⟨t5,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨(((b+(b+(b+(a+b)+(a+b)))))), (((b+(b+(b+(a+b)+(a+b)))))+(b+(b+(b+(b+(a+b)+(a+b))))+t4)), (((((d+(a+b))))+t4)), (((((w+g+(a+b)))+(((a+b))))+t4)), ((((b+(b+(a+b)+(a+b))))+b+t4)), .long⟩ := validOf (m := .banBoth) (n := 5) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d485 a b d g t4 w h6 h5 h4 h2 h1 c2 u4
  · have hh : Valid ⟨((b+(b+(b+(b+(a+b)+(a+b))))+t4)), (((b+(b+(b+(a+b)+(a+b)))))+(b+(b+(b+(b+(a+b)+(a+b))))+t4)), (((((d+(a+b))))+t4)), (((((w+g+(a+b)))+(((a+b))))+t4)), ((((b+(b+(a+b)+(a+b))))+b+t4)+((b+(b+(b+(a+b)+(a+b)))))), .long⟩ := validOf (m := .banBoth) (n := 5) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d487 a b d g t4 w c2 h5 h2 h6 h4 h1 u4
  · exact d489 a b g t4 w h1 c0 h2 h3 h0
  · exact d491 a b d g t4 t5 w h4 h1 h5 h2 h6 c0 c1 c4
  · exact d493 a b g t4 w h3 h2 c2 h0 h1
  · exact t
  · exact t
  · exact d495 a b g t4 w h1 h0 c0 h2 h3
  · exact d497 a b g t4 w c1 h5
  · exact d499 a b g t4 w h5 c1


private theorem d366 (a b d g w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : (b < w+g))
  (h4 : (3*w+(a+b)+g+2*d < 2*(b+(a+b)) ∨ 3*(w+(a+b))+g < 2*(a+b)))
  (tree : Walk 7 .banBoth ⟨b, (b+(b+(b+(a+b)+(a+b)))), (((d+(a+b)))), (((w+g+(a+b)))+(((a+b)))), ((b+(b+(a+b)+(a+b)))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t4,c0,c1,_,_,_,t⟩ |
    ⟨t4,f4,_,_,c2,_,_,_,t⟩ |
    ⟨t4,_,_,_,_,_,c5,t⟩ |
    ⟨t4,_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · exact d367 a b d g w h0 h1 h2 h3 h4 v3 t
  · exact d456 a b d g w h0 h1 h2 h3 v3 t
  · exact d478 a b g w c0 v3
  · exact d480 a b d g t4 w h2 h3 h0 h1 c1 c0
  · exact d482 a b g w c2 v3
  · exact d483 a b d g t4 w h0 h1 h2 h3 h4 v3 c5 t
  · exact d501 a b g w c2 v3
  · exact d503 a b d g w c2
  · exact d505 a b d g w c3
  · exact d507 a b d g w c3


private theorem d342 (a b d g w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : (b < w+g))
  (h4 : (3*w+(a+b)+g+2*d < 2*(b+(a+b)) ∨ 3*(w+(a+b))+g < 2*(a+b)))
  (tree : Walk 8 .banBoth ⟨b, (b+(b+(a+b)+(a+b))), ((d+(a+b))), ((w+g+(a+b))), (((a+b))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t3,_,_,c2,_,_,t⟩ |
    ⟨t3,f3,c0,c1,_,_,_,_,t⟩ |
    ⟨t3,_,_,c2,_,_,_,t⟩ |
    ⟨t3,c0,c1,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d344 a b g w h1 h0 c0 h2
  · exact d346 a b g w c0 h2 h1 h0
  · have hh : Valid ⟨((b+(b+(a+b)+(a+b)))), (b+(b+(b+(a+b)+(a+b)))), (((d+(a+b)))), (((w+g+(a+b)))), ((((a+b)))), .short⟩ := validOf (m := .banBoth) (n := 7) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d348 a b d g w h4 h2 u4
  · exact d350 a b g w h1 h2 c2 h0
  · exact d352 a b d g t3 w h2 h1 c1 h0 c0 h3
  · exact d354 a b g w h2 h1 c2 h0
  · exact d355 a b d g t3 w h0 h1 h2 h3 c0 c1 t
  · exact d366 a b d g w h0 h1 h2 h3 h4 t
  · exact d509 a b g w c0 h0 h1 h2
  · exact d511 a b g w h0 h1 c0 h2


private theorem d546 (a b d g t3 t6 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : (b < w+g))
  (h4 : (((((w+g+(a+b)))+t3)+((((a+b))+b))) < ((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3))))
  (h5 : ((((((b+(a+b)+(a+b)))))) ≤ t6))
  (h6 : (3*(((((w+g+(a+b)))+t3)+((((a+b))+b))))+t6+2*(((((d+(a+b)))+t3))) < 2*((((((b+(a+b)+(a+b))))))+(((((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)))) ∨ 3*((((((w+g+(a+b)))+t3)+((((a+b))+b))))+t6) < 2*(((((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3))) ∨ 3*((((((w+g+(a+b)))+t3)+((((a+b))+b))))+t6)+2*(((((d+(a+b)))+t3))) < 2*((((((b+(a+b)+(a+b))))))+(((((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)))+(((((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3))))))
  (h7 : ((((((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)))+t6 < (((((w+g+(a+b)))+t3)+((((a+b))+b))))+(((((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)))))
  (tree : Walk 4 .banBothL ⟨((((((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)))), ((((((b+(a+b)+(a+b))))))+(((((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)))+t6), ((((((d+(a+b)))+t3)))+t6), ((((((w+g+(a+b)))+t3)+((((a+b))+b))))+t6), ((((((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)))+(((((b+(a+b)+(a+b))))))+t6), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t7,c0,c1,_,_,c4,t⟩ |
    ⟨t7,f7,_,_,c2,_,_,_,t⟩ |
    ⟨t7,_,_,_,_,_,_,t⟩ |
    ⟨t7,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨(((((((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3))))), (((((((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3))))+((((((b+(a+b)+(a+b))))))+(((((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)))+t6)), (((((((d+(a+b)))+t3)))+t6)), (((((((w+g+(a+b)))+t3)+((((a+b))+b))))+t6)), (((((((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)))+(((((b+(a+b)+(a+b))))))+t6)), .long⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d548 a b d g t3 t6 w h7 h3 h1 h6 h0 h2 u4
  · have hh : Valid ⟨(((((((b+(a+b)+(a+b))))))+(((((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)))+t6)), (((((((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3))))+((((((b+(a+b)+(a+b))))))+(((((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)))+t6)), (((((((d+(a+b)))+t3)))+t6)), (((((((w+g+(a+b)))+t3)+((((a+b))+b))))+t6)), (((((((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)))+(((((b+(a+b)+(a+b))))))+t6)+((((((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3))))), .long⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d550 a b d g t3 t6 w h2 u4 h6 h0 h7 h3 h1
  · exact d552 a b g t3 t6 w h0 c0 h5 h3 h7 h2 h1
  · exact d554 a b d g t3 t6 t7 w h4 h0 c1 h3 c0 h2 h7 h1 c4
  · exact d556 a b g t3 t6 w h7 h3 h1 h2 h0 h5 c2
  · exact t
  · exact t
  · exact d558 a b g t3 t6 w h3 h1 c0 h5 h7 h2 h0
  · exact d560 a b g t3 t6 w c1 h4
  · exact d562 a b g t3 t6 w h4 c1


private theorem d535 (a b d g t3 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : (b < w+g))
  (h4 : (3*(((w+g+(a+b)))+t3)+((((a+b))+b))+2*(((d+(a+b)))+t3) < 2*((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)) ∨ 3*(((w+g+(a+b)))+t3)+((((a+b))+b)) < 2*(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)))
  (h5 : (((((w+g+(a+b)))+t3)+((((a+b))+b))) < ((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3))))
  (tree : Walk 5 .banBoth ⟨(((((b+(a+b)+(a+b)))))), (((((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3))), (((((d+(a+b)))+t3))), (((((w+g+(a+b)))+t3)+((((a+b))+b)))), (((((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,v4,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t6,c0,c1,_,_,_,t⟩ |
    ⟨t6,f6,_,_,c2,_,_,_,t⟩ |
    ⟨t6,c0,c1,_,_,_,c5,t⟩ |
    ⟨t6,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · have hh : Valid ⟨((((((b+(a+b)+(a+b))))))), ((((((b+(a+b)+(a+b))))))+(((((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)))), ((((((d+(a+b)))+t3)))), ((((((w+g+(a+b)))+t3)+((((a+b))+b))))), ((((((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d537 a b d g t3 w h4 h1 h3 h0 h2 u4
  · have hh : Valid ⟨((((((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)))), ((((((b+(a+b)+(a+b))))))+(((((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)))), ((((((d+(a+b)))+t3)))), ((((((w+g+(a+b)))+t3)+((((a+b))+b))))), ((((((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)))+(((((b+(a+b)+(a+b))))))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d539 a b d g t3 w h4 h3 u4 h1 h0 h2
  · exact d541 a b g t3 w c0 h5
  · exact d543 a b d g t3 t6 w v4 c1 h3 h1 c0 h0 h2
  · exact d545 a b g t3 w c2 h5
  · exact d546 a b d g t3 t6 w h0 h1 h2 h3 h5 c0 c1 c5 t
  · exact d564 a b g t3 w c2 h5
  · exact d566 a b g t3 w h5 c0
  · exact d568 a b g t3 w c1 h2 h0 h3 h1
  · exact d570 a b g t3 w h5 c4


private theorem d571 (a b d g t3 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : (b < w+g))
  (h4 : (((((w+g+(a+b)))+t3)+((((a+b))+b))) < ((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3))))
  (tree : Walk 5 .banBoth ⟨(((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3))), (((((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3))), (((((d+(a+b)))+t3))), (((((w+g+(a+b)))+t3)+((((a+b))+b)))), (((((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3))+((((b+(a+b)+(a+b)))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,v4,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t6,_,_,_,_,c4,t⟩ |
    ⟨t6,f6,_,_,c2,_,_,_,t⟩ |
    ⟨t6,_,_,_,_,c4,_,t⟩ |
    ⟨t6,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d573 a b g t3 w v3 c2 h4
  · exact d575 a b g t3 w v3 c2 h4
  · exact d577 a b g t3 w v4 h3 h1 c0 h2 h0
  · exact d579 a b g t3 w c4 v3 h4
  · exact d581 a b g t3 w h2 h0 v4 c2 h3 h1
  · exact d583 a b g t3 w v3 h4 c4
  · exact d585 a b g t3 w h3 h2 c2 h1 h0 v4
  · exact d587 a b g t3 w h0 h3 h1 h2 v4 c0
  · exact d589 a b g t3 w h4 c1
  · exact d591 a b g t3 w c1 h4


private theorem d598 (a b d g t3 t5 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : (b < w+g))
  (h4 : ((b+(b+(a+b)+(a+b))) ≤ t3))
  (h5 : (((((w+g+(a+b)))+t3)+((((a+b))+b))) < ((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3))))
  (h6 : (3*((((w+g+(a+b)))+t3)+((((a+b))+b)))+t5+2*((((d+(a+b)))+t3)) < 2*(((((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3))) ∨ 3*(((((w+g+(a+b)))+t3)+((((a+b))+b)))+t5) < 2*((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)) ∨ 3*(((((w+g+(a+b)))+t3)+((((a+b))+b)))+t5)+2*((((d+(a+b)))+t3)) < 2*(((((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3))+((((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)))))
  (h7 : (((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3))+t5 < ((((w+g+(a+b)))+t3)+((((a+b))+b)))+((((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3))))
  (tree : Walk 5 .banBothL ⟨(((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3))), (((((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3))+t5), (((((d+(a+b)))+t3))+t5), (((((w+g+(a+b)))+t3)+((((a+b))+b)))+t5), (((((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3))+((((b+(a+b)+(a+b)))))+t5), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t6,c0,c1,_,_,c4,t⟩ |
    ⟨t6,f6,_,_,c2,_,_,_,t⟩ |
    ⟨t6,_,_,_,_,_,_,t⟩ |
    ⟨t6,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨((((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)))), ((((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)))+(((((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3))+t5)), ((((((d+(a+b)))+t3))+t5)), ((((((w+g+(a+b)))+t3)+((((a+b))+b)))+t5)), ((((((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3))+((((b+(a+b)+(a+b)))))+t5)), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d600 a b d g t3 t5 w h1 h7 h3 h0 h6 h2 u4
  · have hh : Valid ⟨((((((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3))+t5)), ((((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)))+(((((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3))+t5)), ((((((d+(a+b)))+t3))+t5)), ((((((w+g+(a+b)))+t3)+((((a+b))+b)))+t5)), ((((((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3))+((((b+(a+b)+(a+b)))))+t5)+(((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d602 a b d g t3 t5 w h0 h7 h3 h1 h6 u4 h2
  · exact d604 a b g t3 t5 w h0 h1 h2 h3 h4 c0
  · exact d606 a b d g t3 t5 t6 w c1 h1 h5 h0 c0 h3 h7 h2 c4
  · exact d608 a b g t3 t5 w h0 h1 c2 h4 h3 h2
  · exact t
  · exact t
  · exact d610 a b g t3 t5 w h2 h1 h4 h0 c0 h3
  · exact d612 a b g t3 t5 w h5 c1
  · exact d614 a b g t3 t5 w h5 c1


private theorem d534 (a b d g t3 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : (b < w+g))
  (h4 : ((b+(b+(a+b)+(a+b))) ≤ t3))
  (h5 : (3*(((w+g+(a+b)))+t3)+((((a+b))+b))+2*(((d+(a+b)))+t3) < 2*((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)) ∨ 3*(((w+g+(a+b)))+t3)+((((a+b))+b)) < 2*(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)))
  (tree : Walk 6 .banBoth ⟨((((b+(a+b)+(a+b))))), ((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)), ((((d+(a+b)))+t3)), ((((w+g+(a+b)))+t3)+((((a+b))+b))), ((((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t5,c0,c1,_,_,_,t⟩ |
    ⟨t5,f5,_,_,c2,_,_,_,t⟩ |
    ⟨t5,_,c1,_,_,_,c5,t⟩ |
    ⟨t5,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · exact d535 a b d g t3 w h0 h1 h2 h3 h5 v3 t
  · exact d571 a b d g t3 w h0 h1 h2 h3 v3 t
  · exact d593 a b g t3 w c0 v3
  · exact d595 a b d g t3 t5 w h1 h2 c0 h4 h3 h0 c1
  · exact d597 a b g t3 w v3 c2
  · exact d598 a b d g t3 t5 w h0 h1 h2 h3 h4 v3 c1 c5 t
  · exact d616 a b g t3 w c2 v3
  · exact d618 a b g t3 w v3 c0
  · exact d620 a b g t3 w h3 c1 h0 h1 h2
  · exact d622 a b g t3 w c4 v3


private theorem d519 (a b d g t3 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : (b < w+g))
  (h4 : ((b+(b+(a+b)+(a+b))) ≤ t3))
  (h5 : (3*((w+g+(a+b)))+t3+2*((d+(a+b))) < 2*(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))) ∨ 3*(((w+g+(a+b)))+t3) < 2*(b+(b+(a+b)+(a+b))) ∨ 3*(((w+g+(a+b)))+t3)+2*((d+(a+b))) < 2*(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+(((a+b))+b))))
  (tree : Walk 7 .banBoth ⟨(((b+(a+b)+(a+b)))), (((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3), (((d+(a+b)))+t3), (((w+g+(a+b)))+t3), ((((a+b))+b)), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t4,_,_,c2,_,_,t⟩ |
    ⟨t4,f4,c0,c1,_,_,_,_,t⟩ |
    ⟨t4,_,_,c2,_,_,_,t⟩ |
    ⟨t4,c0,c1,_,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d521 a b g t3 w c0 h0 h3 h2 h1
  · exact d523 a b g t3 w h2 c0 h1 h0 h3
  · have hh : Valid ⟨((((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)), ((((b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+t3)), ((((d+(a+b)))+t3)), ((((w+g+(a+b)))+t3)), (((((a+b))+b))), .short⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d525 a b d g t3 w h5 h3 u4 h0 h2 h1
  · exact d527 a b g t3 w h3 h2 h0 c2 h1
  · exact d529 a b d g t3 t4 w c1 c0 h4 h2 h0 h1 h3
  · exact d531 a b g t3 w h1 c2 h2 h0 h3
  · exact d533 a b d g t3 t4 w h2 h1 c0 h4 h0 c1 h3
  · exact d534 a b d g t3 w h0 h1 h2 h3 h4 c2 t
  · exact d624 a b g t3 w h1 h0 c0 h2 h3
  · exact d626 a b g t3 w h2 h0 c0 h3 h1


private theorem d649 (a b d g t5 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : (b < w+g))
  (h4 : ((((b+(b+(a+b)+(a+b))))) ≤ t5))
  (h5 : (3*((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+t5+2*((((d+(a+b)))+((b+(a+b)+(a+b))))) < 2*((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))) ∨ 3*(((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+t5) < 2*(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))) ∨ 3*(((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+t5)+2*((((d+(a+b)))+((b+(a+b)+(a+b))))) < 2*((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))))
  (tree : Walk 5 .banBothL ⟨((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))), ((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))+t5), (((((d+(a+b)))+((b+(a+b)+(a+b)))))+t5), (((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+t5), (((((b+(a+b)+(a+b)))))), .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t6,c0,_,_,_,_,c5,t⟩ |
    ⟨t6,_,_,_,_,_,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · have hh : Valid ⟨(((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))), (((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))+t5)), ((((((d+(a+b)))+((b+(a+b)+(a+b)))))+t5)), ((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+t5)), ((((((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))+t5)), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d651 a b d g t5 w h5 h2 h1 h3 h0 u4
  · have hh : Valid ⟨(((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))+t5)), (((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))+t5)), ((((((d+(a+b)))+((b+(a+b)+(a+b)))))+t5)), ((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+t5)), ((((((b+(a+b)+(a+b))))))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d653 a b d g t5 w h1 h5 h3 h0 u4 h2
  · exact d655 a b g t5 t6 w h3 h1 c0 h2 h0 c5
  · exact t
  · exact d657 a b d g t5 w c3 h0 h4 h1 h3 h2
  · exact d659 a b d g t5 w h1 h2 c3 h0 h3 h4


private theorem d671 (a b d g t6 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : (b < w+g))
  (h4 : ((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b)))))) < ((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))))
  (h5 : (((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+t6 < (((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))))
  (tree : Walk 4 .banBothL ⟨(((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))), (((((b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+t6), ((((((d+(a+b)))+((b+(a+b)+(a+b))))))+t6), ((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))+t6), (((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b))))))+t6), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t7,_,_,_,_,c4,t⟩ |
    ⟨t7,f7,_,_,c2,_,_,_,t⟩ |
    ⟨t7,_,_,_,_,_,_,t⟩ |
    ⟨t7,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d673 a b g t6 w h3 h5 h2 h4 h0 h1 c2
  · exact d675 a b g t6 w h0 h4 c2 h5 h1 h2 h3
  · exact d677 a b g t6 w h3 c0 h0 h2 h1
  · exact d679 a b g t6 w h1 h2 h4 h0 h3 h5 c4
  · exact d681 a b g t6 w h1 h3 h0 c2 h2
  · exact t
  · exact t
  · exact d683 a b g t6 w c0 h3 h0 h1 h2
  · exact d685 a b g t6 w h4 c1
  · exact d687 a b g t6 w c1 h4


private theorem d660 (a b d g w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : (b < w+g))
  (tree : Walk 5 .banBoth ⟨((((b+(b+(a+b)+(a+b)))))), ((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))), (((((d+(a+b)))+((b+(a+b)+(a+b)))))), (((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b)))))), ((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t6,c0,c1,_,_,_,t⟩ |
    ⟨t6,f6,_,_,c2,_,_,_,t⟩ |
    ⟨t6,_,_,_,_,_,c5,t⟩ |
    ⟨t6,_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · have hh : Valid ⟨(((((b+(b+(a+b)+(a+b))))))), (((((b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))), ((((((d+(a+b)))+((b+(a+b)+(a+b))))))), ((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))), (((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d662 a b g w h1 u4 h0 h2
  · have hh : Valid ⟨(((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))), (((((b+(b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))), ((((((d+(a+b)))+((b+(a+b)+(a+b))))))), ((((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))+((((b+(a+b)+(a+b))))))), (((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))))+((((b+(b+(a+b)+(a+b))))))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d664 a b g w u4 h2 h1 h0
  · exact d666 a b g w v3 c0
  · exact d668 a b d g t6 w h1 h2 h0 h3 c0 c1
  · exact d670 a b g w c2 v3
  · exact d671 a b d g t6 w h0 h1 h2 h3 v3 c5 t
  · exact d689 a b g w c2 v3
  · exact d691 a b d g w c2
  · exact d693 a b d g w c3
  · exact d695 a b d g w c3


private theorem d636 (a b d g w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : (b < w+g))
  (tree : Walk 6 .banBoth ⟨(((b+(b+(a+b)+(a+b))))), (((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b))))), ((((d+(a+b)))+((b+(a+b)+(a+b))))), ((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b))))), ((((b+(a+b)+(a+b))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t5,_,_,c2,_,_,t⟩ |
    ⟨t5,f5,c0,c1,_,_,_,_,t⟩ |
    ⟨t5,_,_,c2,_,_,_,t⟩ |
    ⟨t5,c0,c1,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d638 a b g w h3 h0 c0 h1 h2
  · exact d640 a b g w h1 c0 h2 h3 h0
  · have hh : Valid ⟨((((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))), ((((b+(b+(a+b)+(a+b)))))+(((b+(b+(a+b)+(a+b))))+(((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))))), (((((d+(a+b)))+((b+(a+b)+(a+b)))))), (((((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))))), (((((b+(a+b)+(a+b)))))), .short⟩ := validOf (m := .banBoth) (n := 5) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d642 a b g w u4 h1 h0 h2 h3
  · exact d644 a b g w c2 h3 h1 h0 h2
  · exact d646 a b d g t5 w h3 h1 c0 c1 h2 h0
  · exact d648 a b g w h1 h3 h0 c2 h2
  · exact d649 a b d g t5 w h0 h1 h2 h3 c0 c1 t
  · exact d660 a b d g w h0 h1 h2 h3 t
  · exact d697 a b g w h3 c0 h1 h2 h0
  · exact d699 a b g w h3 h1 c0 h2 h0


private theorem d635 (a b d g w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : (b < w+g))
  (tree : Walk 7 .banBothV ⟨((b+(b+(a+b)+(a+b)))), (((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))), (((d+(a+b)))+((b+(a+b)+(a+b)))), (((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))), (((b+(a+b)+(a+b)))), .forced⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t4,c0,c1,_,_,_,t⟩ |
    ⟨t4,c0,_,_,_,_,c5,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · exact d636 a b d g w h0 h1 h2 h3 t
  · exact t
  · exact d701 a b d g t4 w c0 h0 h3 c1 h2 h1
  · exact d703 a b g t4 w h1 h0 h3 c0 h2 c5
  · exact d705 a b d g w c3
  · exact d707 a b d g w c3


private theorem d512 (a b d g w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : (b < w+g))
  (tree : Walk 8 .banBoth ⟨((b+(a+b)+(a+b))), (b+(b+(a+b)+(a+b))), ((d+(a+b))), ((w+g+(a+b))), (((a+b))+b), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t3,c0,c1,_,_,_,t⟩ |
    ⟨t3,f3,_,_,c2,_,_,_,t⟩ |
    ⟨t3,c0,_,_,_,_,c5,t⟩ |
    ⟨t3,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,_,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · have hh : Valid ⟨(((b+(a+b)+(a+b)))), (((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))), (((d+(a+b)))), (((w+g+(a+b)))), ((((a+b))+b)), .long⟩ := validOf (m := .banBoth) (n := 7) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d514 a b g w h2 u4 h1 h0 h3
  · have hh : Valid ⟨((b+(b+(a+b)+(a+b)))), (((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))), (((d+(a+b)))), (((w+g+(a+b)))), ((((a+b))+b)+((b+(a+b)+(a+b)))), .long⟩ := validOf (m := .banBoth) (n := 7) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d516 a b g w h0 h3 h2 h1 u4
  · exact d518 a b g w h2 h1 c0 h3 h0
  · exact d519 a b d g t3 w h0 h1 h2 h3 c0 c1 t
  · exact d628 a b g w h1 h2 c2 h3 h0
  · exact d630 a b g t3 w h2 h3 h0 c5 c0 h1
  · exact d632 a b g w h0 c2 h2 h1 h3
  · have hh : Valid ⟨(((b+(a+b)+(a+b)))), (((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))), (((d+(a+b)))), (((w+g+(a+b)))+(((a+b))+b)), ((b+(b+(a+b)+(a+b)))), .long⟩ := validOf (m := .banBoth) (n := 7) t
    obtain ⟨_,_,_,u3,_,_,_,_⟩ := hh
    exact d634 a b g w c0 u3
  · exact d635 a b d g w h0 h1 h2 h3 t
  · have hh : Valid ⟨((b+(b+(a+b)+(a+b)))), (((b+(a+b)+(a+b)))+(b+(b+(a+b)+(a+b)))+((b+(a+b)+(a+b)))), (((d+(a+b)))+((b+(a+b)+(a+b)))), (((w+g+(a+b)))+(((a+b))+b)+((b+(a+b)+(a+b)))), (((b+(a+b)+(a+b)))), .long⟩ := validOf (m := .banBothV) (n := 7) t
    obtain ⟨_,_,_,u3,_,_,_,_⟩ := hh
    exact d709 a b g w c4 u3


private theorem d341 (a b d g w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : (b < w+g))
  (h4 : (3*w+(a+b)+g+2*d < 2*(b+(a+b)) ∨ 3*(w+(a+b))+g < 2*(a+b)))
  (tree : Walk 9 .banBoth ⟨b, (b+(a+b)+(a+b)), (d+(a+b)), (w+g+(a+b)), ((a+b)), .forced⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t2,c0,c1,_,_,_,t⟩ |
    ⟨t2,c0,_,_,_,_,c5,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · exact d342 a b d g w h0 h1 h2 h3 h4 t
  · exact d512 a b d g w h0 h1 h2 h3 t
  · exact d711 a b d g t2 w c0 c1 h3 h2 h1 h0
  · exact d713 a b g t2 w h0 h1 c0 c5 h2
  · exact d715 a b d g w h2 h0 h3 c3 h1
  · exact d717 a b d g w h3 h2 h0 h1 c3


private theorem d272 (a b d g w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (tree : Walk 10 .banBoth ⟨b, (a+b), d, w, g, .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t1,c0,_,_,_,_,c5,t⟩ |
    ⟨t1,c0,_,c2,_,_,t⟩ |
    ⟨c0,_,_,c3,t⟩ |
    ⟨c0,_,_,_,c4,t⟩
  · have hh : Valid ⟨b, (b+(a+b)), d, w, (g+(a+b)), .long⟩ := validOf (m := .banBoth) (n := 9) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d274 a b w h1 h0 u4
  · have hh : Valid ⟨((a+b)), (b+(a+b)), d, w, g, .long⟩ := validOf (m := .banBoth) (n := 9) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d276 a b w h0 h1 u4
  · exact d278 a b g t1 w c0 h1 h0 c5 h2
  · exact d279 a b d g t1 w h0 h1 h2 c0 c2 t
  · exact d341 a b d g w h0 h1 h2 c0 c3 t
  · exact d719 a b g w c4 h1 h0 c0


private theorem d733 (a b d g t0 t2 w : Nat)
  (h0 : (w < b))
  (h1 : (g ≤ b))
  (h2 : (b+t0 < w+g))
  (tree : Walk 7 .banBoth ⟨((b+(b+(a+b+t0))+t2)), (b+(b+(b+(a+b+t0))+t2)), ((((d+t0))+t2)), ((((w+t0))+t2)), ((((g+a+t0)))), .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨t4,_,_,c2,_,_,_,t⟩ |
    ⟨t4,_,_,c2,_,_,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d735 a b g t0 t2 w h0 h2 c0 h1
  · exact d737 a b g t0 t2 w c0 h2 h1 h0
  · exact d739 a b g t0 t2 w h2 c2 h0 h1
  · exact d741 a b g t0 t2 w h2 h0 c2 h1
  · exact d743 a b g t0 t2 w c0 h1 h2 h0
  · exact d745 a b g t0 t2 w h1 h2 c0 h0


private theorem d728 (a b d g t0 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (g ≤ b))
  (h3 : (g < w+a))
  (h4 : (b+t0 < w+g))
  (h5 : ((b+(a+b+t0)) < 2*((w+t0))))
  (h6 : ((b+(a+b+t0)) ≤ t2))
  (h7 : ((b+(a+b+t0)) < ((w+t0))+((g+a+t0))))
  (tree : Walk 8 .banBoth ⟨b, (b+(b+(a+b+t0))+t2), (((d+t0))+t2), (((w+t0))+t2), (((g+a+t0))), .long⟩) : False := by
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
  · exact d730 a b g t0 t2 w h4 c0 h1 h2
  · exact d732 a b g t0 t2 w h1 h2 c0 h4
  · exact d733 a b d g t0 t2 w h1 h2 h4 t
  · exact d747 a b g t0 t2 w h2 h4 c2 h1
  · exact d749 a b d g t0 t2 t3 w h1 c0 h5 h4 h0 c1 h6 h3
  · exact d751 a b g t0 t2 w h1 h2 c2 h4
  · exact d753 a b d g t0 t2 t3 w h6 h4 h3 h5 h1 h0 c1 c0
  · exact d755 a b d g t0 t2 w h1 h7 h0 h6 c2 h3 h5 h4
  · exact d757 a b g t0 t2 w h1 c0 h4 h2
  · exact d759 a b g t0 t2 w h2 h1 h4 c0


private theorem d782 (a b d g t0 t4 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b+t0 < w+g))
  (h3 : ((b+(a+b+t0)) < ((w+t0))+((g+a+t0))))
  (h4 : (((g+a+t0)) < ((w+t0))))
  (h5 : ((((b+(a+b+t0)))) ≤ t4))
  (h6 : (3*((((w+t0))+((g+a+t0))+b))+t4+2*((((d+t0))+b)) < 2*((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))) ∨ 3*(((((w+t0))+((g+a+t0))+b))+t4) < 2*(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)) ∨ 3*(((((w+t0))+((g+a+t0))+b))+t4)+2*((((d+t0))+b)) < 2*((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))+b)))
  (tree : Walk 6 .banBothL ⟨((((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))), ((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))+t4), (((((d+t0))+b))+t4), (((((w+t0))+((g+a+t0))+b))+t4), b, .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t5,c0,_,_,_,_,c5,t⟩ |
    ⟨t5,_,_,_,_,_,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · have hh : Valid ⟨(((((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)))), (((((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)))+((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))+t4)), ((((((d+t0))+b))+t4)), ((((((w+t0))+((g+a+t0))+b))+t4)), (b+((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))+t4)), .long⟩ := validOf (m := .banBoth) (n := 5) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d784 a b d g t0 t4 w h0 h3 h1 h4 h6 h2 u4
  · have hh : Valid ⟨(((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))+t4)), (((((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)))+((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))+t4)), ((((((d+t0))+b))+t4)), ((((((w+t0))+((g+a+t0))+b))+t4)), b, .long⟩ := validOf (m := .banBoth) (n := 5) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d786 a b d g t0 t4 w u4 h0 h2 h4 h1 h3 h6
  · exact d788 a b g t0 t4 t5 w h3 c0 h1 h2 h0 h4 c5
  · exact t
  · exact d790 a b d g t0 t4 w h1 h5 h0 h3 h4 c3
  · exact d792 a b d g t0 t4 w c3 h4 h5 h1 h0 h3


private theorem d793 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b+t0 < w+g))
  (h3 : ((b+(a+b+t0)) < ((w+t0))+((g+a+t0))))
  (h4 : (((g+a+t0)) < ((w+t0))))
  (tree : Walk 6 .banBoth ⟨((((b+(a+b+t0))))), ((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))), (((((d+t0))+b))), (((((w+t0))+((g+a+t0))+b))+b), ((((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,v4,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t5,_,_,_,_,c4,t⟩ |
    ⟨t5,f5,_,_,c2,_,_,_,t⟩ |
    ⟨t5,c0,_,_,_,_,c5,t⟩ |
    ⟨t5,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · have hh : Valid ⟨(((((b+(a+b+t0)))))), (((((b+(a+b+t0)))))+((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)))), ((((((d+t0))+b)))), ((((((w+t0))+((g+a+t0))+b))+b)), (((((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)))), .long⟩ := validOf (m := .banBoth) (n := 5) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d795 a b g t0 w h1 h0 v4 h2 u4 h4
  · have hh : Valid ⟨(((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)))), (((((b+(a+b+t0)))))+((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)))), ((((((d+t0))+b)))), ((((((w+t0))+((g+a+t0))+b))+b)), (((((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)))+((((b+(a+b+t0)))))), .long⟩ := validOf (m := .banBoth) (n := 5) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d797 a b g t0 w h4 u4 h2 h0 h1 v4
  · exact d799 a b g t0 w v3 c0
  · exact d801 a b g t0 w h2 v4 h4 c4 h1 h0
  · exact d803 a b g t0 w c2 v3
  · exact d805 a b g t0 t5 w h1 c5 h4 c0 h0
  · exact d807 a b g t0 w v3 c2
  · exact d809 a b g t0 w c0 v3
  · exact d811 a b g t0 w h4 h2 c1 h0 h1 h3
  · exact d813 a b g t0 w c4 v3


private theorem d769 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b+t0 < w+g))
  (h3 : ((b+(a+b+t0)) < ((w+t0))+((g+a+t0))))
  (h4 : (((g+a+t0)) < ((w+t0))))
  (tree : Walk 7 .banBoth ⟨(((b+(a+b+t0)))), (((b+(a+b+t0)))+(b+(b+(a+b+t0))+b)), ((((d+t0))+b)), ((((w+t0))+((g+a+t0))+b)), b, .long⟩) : False := by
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
  · exact d771 a b g t0 w h0 h2 h4 h1 h3 c0
  · exact d773 a b g t0 w h4 h3 c0 h0 h2 h1
  · have hh : Valid ⟨((((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))), ((((b+(a+b+t0))))+(((b+(a+b+t0)))+(b+(b+(a+b+t0))+b))), (((((d+t0))+b))), (((((w+t0))+((g+a+t0))+b))), b, .short⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d775 a b g t0 w h4 h3 u4 h1 h2 h0
  · exact d777 a b g t0 w h1 h3 h4 h2 h0 c2
  · exact d779 a b d g t0 t4 w h0 h4 h3 c0 c1 h1 h2
  · exact d781 a b g t0 w h3 h0 h1 h2 h4 c2
  · exact d782 a b d g t0 t4 w h0 h1 h2 h3 h4 c0 c1 t
  · exact d793 a b d g t0 w h0 h1 h2 h3 h4 t
  · exact d815 a b g t0 w h3 h4 c0 h1 h0 h2
  · exact d817 a b g t0 w h0 h2 h1 h4 c0 h3


private theorem d768 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b+t0 < w+g))
  (h3 : ((b+(a+b+t0)) < ((w+t0))+((g+a+t0))))
  (h4 : (((g+a+t0)) < ((w+t0))))
  (tree : Walk 8 .banBothV ⟨((b+(a+b+t0))), (b+(b+(a+b+t0))+b), (((d+t0))+b), (((w+t0))+((g+a+t0))+b), b, .forced⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t3,c0,c1,_,_,_,t⟩ |
    ⟨t3,c0,_,_,_,_,c5,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · exact d769 a b d g t0 w h0 h1 h2 h3 h4 t
  · exact t
  · exact d819 a b d g t0 t3 w c1 h3 h1 h2 h4 c0 h0
  · exact d821 a b g t0 t3 w c5 c0 h2 h4 h0 h3 h1
  · exact d823 a b d g t0 w h3 h4 h2 h0 c3 h1
  · exact d825 a b d g t0 w h2 h3 c3 h4 h1 h0


private theorem d721 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (g ≤ b))
  (h3 : (g < w+a))
  (h4 : (b+t0 < w+g))
  (tree : Walk 9 .banBoth ⟨b, (b+(a+b+t0)), ((d+t0)), ((w+t0)), ((g+a+t0)), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,v4,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t2,c0,_,c2,_,_,t⟩ |
    ⟨t2,f2,_,_,c2,_,_,_,t⟩ |
    ⟨t2,c0,_,_,_,_,c5,t⟩ |
    ⟨t2,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨c0,c1,_,_,t⟩ |
    ⟨c0,c1,_,_,c4,t⟩
  · have hh : Valid ⟨b, (b+(b+(a+b+t0))), (((d+t0))), (((w+t0))), (((g+a+t0))), .long⟩ := validOf (m := .banBoth) (n := 8) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d723 a b g t0 w h3 u4 h4 h1
  · have hh : Valid ⟨((b+(a+b+t0))), (b+(b+(a+b+t0))), (((d+t0))), (((w+t0))), (((g+a+t0))+b), .long⟩ := validOf (m := .banBoth) (n := 8) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d725 a b g t0 w h1 h4 u4 h3
  · exact d727 a b g t0 w h4 c0 h0 h1 v4
  · exact d728 a b d g t0 t2 w h0 h1 h2 h3 h4 v4 c0 c2 t
  · exact d761 a b g t0 w h4 v4 h1 h0 c2
  · exact d763 a b g t0 t2 w c5 h4 c0 h2 h1
  · exact d765 a b g t0 w c2 h4 h1 v4 h0
  · exact d767 a b g t0 w h0 h4 c0 h1 v4
  · exact d768 a b d g t0 w h0 h1 h4 c0 c1 t
  · exact d827 a b g t0 w c0 c4 h0 h4 c1 h1


private theorem d828 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (g < w+a))
  (h3 : (b+t0 < w+g))
  (tree : Walk 9 .banBoth ⟨((a+b+t0)), (b+(a+b+t0)), ((d+t0)), ((w+t0)), ((g+a+t0)+b), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,v4,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,c1,_,t⟩ |
    ⟨_,c1,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t2,_,_,_,c3,c4,t⟩ |
    ⟨t2,f2,_,_,c2,_,_,_,t⟩ |
    ⟨t2,c0,_,_,c3,_,c5,t⟩ |
    ⟨t2,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨(((a+b+t0))), (((a+b+t0))+(b+(a+b+t0))), (((d+t0))), (((w+t0))), (((g+a+t0)+b)), .long⟩ := validOf (m := .banBoth) (n := 8) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d830 a b g t0 w h3 c1 u4 v4 h0 h1
  · have hh : Valid ⟨((b+(a+b+t0))), (((a+b+t0))+(b+(a+b+t0))), (((d+t0))), (((w+t0))), (((g+a+t0)+b)+((a+b+t0))), .long⟩ := validOf (m := .banBoth) (n := 8) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d832 a b g t0 w u4 h0 h1 v4 c1 h3
  · exact d834 a b g t0 w h2 v4 h1 h3 h0 c0
  · exact d836 a b g t0 w h3 c4 c3 h1 v4 h0
  · exact d838 a b g t0 w h1 v4 h0 c2 h2 h3
  · exact d840 a b g t0 t2 w h0 c5 c3 c0 h1
  · exact d842 a b g t0 w h3 h2 h1 c2 v4 h0
  · exact d844 a b g t0 w h3 h1 h2 h0 v4 c0
  · exact d846 a b g t0 w c1 v4 h3 h0 h1
  · exact d848 a b g t0 w h1 c1 h0 v4 h3


private theorem d856 (a b d g t0 t1 w : Nat)
  (h0 : (w < b))
  (h1 : (g < w+a))
  (h2 : (a ≤ t0))
  (h3 : (b+t0 < w+g))
  (h4 : ((a+b+t0) ≤ t1))
  (h5 : (3*(w+t0)+t1+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+t1) < 2*(a+b+t0) ∨ 3*((w+t0)+t1)+2*(d+t0) < 2*(b+(a+b+t0)+(g+a+t0))))
  (tree : Walk 8 .banBoth ⟨((b+(a+b+t0)+t1)), (b+(b+(a+b+t0)+t1)), (((d+t0)+t1)), (((w+t0)+t1)), (((g+a+t0))), .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨t3,c0,_,c2,_,_,c5,t⟩ |
    ⟨t3,_,_,c2,_,_,t⟩ |
    ⟨c0,_,_,c3,t⟩ |
    ⟨c0,_,_,c3,c4,t⟩
  · have hh : Valid ⟨(((b+(a+b+t0)+t1))), (((b+(a+b+t0)+t1))+(b+(b+(a+b+t0)+t1))), ((((d+t0)+t1))), ((((w+t0)+t1))), ((((g+a+t0)))+(b+(b+(a+b+t0)+t1))), .long⟩ := validOf (m := .banBoth) (n := 7) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d858 a b g t0 t1 w h0 h2 c0 h1 h3 u4
  · have hh : Valid ⟨((b+(b+(a+b+t0)+t1))), (((b+(a+b+t0)+t1))+(b+(b+(a+b+t0)+t1))), ((((d+t0)+t1))), ((((w+t0)+t1))), ((((g+a+t0)))), .long⟩ := validOf (m := .banBoth) (n := 7) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d860 a b g t0 t1 w h0 h2 h1 c0 u4 h3
  · exact d862 a b g t0 t1 t3 w h4 c0 h3 h1 h2 h0 c2 c5
  · exact d864 a b d g t0 t1 w h1 h0 h2 c2 h5 h4 h3
  · exact d866 a b d g t0 t1 w c3 h2 h4 h1 h5 c0 h0
  · exact d868 a b d g t0 t1 w h4 c3 c0 h0 h1 h2 c4


private theorem d875 (a b d g t0 t1 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (g < w+a))
  (h3 : (a ≤ t0))
  (h4 : (b+t0 < w+g))
  (h5 : ((a+b+t0) ≤ t1))
  (h6 : (b ≤ t2))
  (h7 : (3*((w+t0)+t1)+t2+2*((d+t0)+t1) < 2*(b+(b+(a+b+t0)+t1)) ∨ 3*(((w+t0)+t1)+t2) < 2*(b+(a+b+t0)+t1) ∨ 3*(((w+t0)+t1)+t2)+2*((d+t0)+t1) < 2*(b+(b+(a+b+t0)+t1)+((g+a+t0)))))
  (tree : Walk 8 .banBothL ⟨((b+(a+b+t0)+t1)), (b+(b+(a+b+t0)+t1)+t2), (((d+t0)+t1)+t2), (((w+t0)+t1)+t2), (((g+a+t0))), .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t3,c0,_,_,_,_,c5,t⟩ |
    ⟨t3,_,_,_,_,_,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · have hh : Valid ⟨(((b+(a+b+t0)+t1))), (((b+(a+b+t0)+t1))+(b+(b+(a+b+t0)+t1)+t2)), ((((d+t0)+t1)+t2)), ((((w+t0)+t1)+t2)), ((((g+a+t0)))+(b+(b+(a+b+t0)+t1)+t2)), .long⟩ := validOf (m := .banBoth) (n := 7) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d877 a b d g t0 t1 t2 w h4 h0 h2 h1 h5 h3 h7 u4
  · have hh : Valid ⟨((b+(b+(a+b+t0)+t1)+t2)), (((b+(a+b+t0)+t1))+(b+(b+(a+b+t0)+t1)+t2)), ((((d+t0)+t1)+t2)), ((((w+t0)+t1)+t2)), ((((g+a+t0)))), .long⟩ := validOf (m := .banBoth) (n := 7) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d879 a b d g t0 t1 t2 w h2 h1 h4 u4 h7 h5 h3 h0
  · exact d881 a b g t0 t1 t2 t3 w h1 h2 h3 c0 h5 h0 h4 c5
  · exact t
  · exact d883 a b d g t0 t1 t2 w h1 h6 c3 h0 h2 h5 h3 h4
  · exact d885 a b d g t0 t1 t2 w h1 h0 c3 h5 h2 h3 h4 h6


private theorem d887 (a b d g t0 t1 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (g < w+a))
  (h3 : (a ≤ t0))
  (h4 : (b+t0 < w+g))
  (h5 : ((a+b+t0) ≤ t1))
  (h6 : ((g+a+t0) < (w+t0) ∨ b+(a+b+t0) < (w+t0)+(g+a+t0)))
  (h7 : (3*((w+t0)+t1)+((g+a+t0))+2*((d+t0)+t1) < 2*(b+(b+(a+b+t0)+t1)) ∨ 3*((w+t0)+t1)+((g+a+t0)) < 2*(b+(a+b+t0)+t1)))
  (h8 : ((((w+t0)+t1)+((g+a+t0))) < (b+(b+(a+b+t0)+t1))))
  (tree : Walk 7 .banBoth ⟨b, (b+(b+(b+(a+b+t0)+t1))), ((((d+t0)+t1))), ((((w+t0)+t1)+((g+a+t0)))), (((b+(a+b+t0)+t1))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t4,c0,c1,_,_,_,t⟩ |
    ⟨t4,f4,_,_,c2,_,_,_,t⟩ |
    ⟨t4,_,_,_,_,c4,_,t⟩ |
    ⟨t4,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · have hh : Valid ⟨b, (b+(b+(b+(b+(a+b+t0)+t1)))), (((((d+t0)+t1)))), (((((w+t0)+t1)+((g+a+t0))))), ((((b+(a+b+t0)+t1)))), .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d889 a b d g t0 t1 w h2 h7 h5 h0 h3 h4 u4
  · have hh : Valid ⟨((b+(b+(b+(a+b+t0)+t1)))), (b+(b+(b+(b+(a+b+t0)+t1)))), (((((d+t0)+t1)))), (((((w+t0)+t1)+((g+a+t0))))), ((((b+(a+b+t0)+t1)))+b), .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d891 a b d g t0 t1 w h0 u4 h3 h5 h2 h4 h7
  · exact d893 a b g t0 t1 w c0 h8
  · exact d895 a b d g t0 t1 t4 w h3 c1 h5 c0 h0 h4 h2 h1
  · exact d897 a b g t0 t1 w c2 h8
  · exact d899 a b d g t0 t1 w c4 h0 h2 h4 h7 h3 h5 h6
  · exact d901 a b g t0 t1 w c2 h8
  · exact d903 a b g t0 t1 w c0 h8
  · have hh : Valid ⟨((b+(b+(b+(a+b+t0)+t1)))), (b+(b+(b+(b+(a+b+t0)+t1)))+b), (((((d+t0)+t1)))+b), (((((w+t0)+t1)+((g+a+t0))))+(((b+(a+b+t0)+t1)))+b), b, .forced⟩ := validOf (m := .banBothV) (n := 6) t
    obtain ⟨_,_,_,u3,_,_,_,_⟩ := hh
    exact d905 a b g t0 t1 w h1 c1 h2 u3 h5
  · exact d907 a b g t0 t1 w h8 c4


private theorem d908 (a b d g t0 t1 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (g < w+a))
  (h3 : (a ≤ t0))
  (h4 : (b+t0 < w+g))
  (h5 : ((a+b+t0) ≤ t1))
  (h6 : ((((w+t0)+t1)+((g+a+t0))) < (b+(b+(a+b+t0)+t1))))
  (tree : Walk 7 .banBoth ⟨((b+(b+(a+b+t0)+t1))), (b+(b+(b+(a+b+t0)+t1))), ((((d+t0)+t1))), ((((w+t0)+t1)+((g+a+t0)))), (((b+(a+b+t0)+t1))+b), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t4,_,_,_,_,c4,t⟩ |
    ⟨t4,f4,_,_,c2,_,_,_,t⟩ |
    ⟨t4,_,_,_,_,c4,_,t⟩ |
    ⟨t4,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d910 a b g t0 t1 w h6 c2 v3
  · exact d912 a b g t0 t1 w c2 v3 h6
  · exact d914 a b g t0 t1 w h2 c0 h4 h5 h3 h1 h0
  · exact d916 a b g t0 t1 w v3 h6 c4
  · exact d918 a b g t0 t1 w h0 h3 c2 h2 h5 h1 h4
  · exact d920 a b g t0 t1 w c4 h6 v3
  · exact d922 a b g t0 t1 w h5 h4 h0 c2 h1 h3 h2
  · exact d924 a b g t0 t1 w h0 c0 h1 h4 h2 h5 h3
  · exact d926 a b g t0 t1 w c1 h6
  · exact d928 a b g t0 t1 w h6 c1


private theorem d935 (a b d g t0 t1 t3 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (g ≤ b))
  (h3 : (g < w+a))
  (h4 : (a ≤ t0))
  (h5 : (b+t0 < w+g))
  (h6 : ((a+b+t0) ≤ t1))
  (h7 : (3*((w+t0)+t1)+((g+a+t0))+2*((d+t0)+t1) < 2*(b+(b+(a+b+t0)+t1)) ∨ 3*((w+t0)+t1)+((g+a+t0)) < 2*(b+(a+b+t0)+t1)))
  (h8 : ((((w+t0)+t1)+((g+a+t0))) < (b+(b+(a+b+t0)+t1))))
  (h9 : (3*(((w+t0)+t1)+((g+a+t0)))+t3+2*(((d+t0)+t1)) < 2*(b+(b+(b+(a+b+t0)+t1))) ∨ 3*((((w+t0)+t1)+((g+a+t0)))+t3) < 2*(b+(b+(a+b+t0)+t1)) ∨ 3*((((w+t0)+t1)+((g+a+t0)))+t3)+2*(((d+t0)+t1)) < 2*(b+(b+(b+(a+b+t0)+t1))+((b+(a+b+t0)+t1)))))
  (h10 : ((b+(b+(a+b+t0)+t1))+t3 < (((w+t0)+t1)+((g+a+t0)))+((b+(a+b+t0)+t1))))
  (tree : Walk 7 .banBothL ⟨((b+(b+(a+b+t0)+t1))), (b+(b+(b+(a+b+t0)+t1))+t3), ((((d+t0)+t1))+t3), ((((w+t0)+t1)+((g+a+t0)))+t3), (((b+(a+b+t0)+t1))+b+t3), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t4,c0,c1,_,_,c4,t⟩ |
    ⟨t4,f4,_,_,c2,_,_,_,t⟩ |
    ⟨t4,_,_,_,_,_,_,t⟩ |
    ⟨t4,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨(((b+(b+(a+b+t0)+t1)))), (((b+(b+(a+b+t0)+t1)))+(b+(b+(b+(a+b+t0)+t1))+t3)), (((((d+t0)+t1))+t3)), (((((w+t0)+t1)+((g+a+t0)))+t3)), ((((b+(a+b+t0)+t1))+b+t3)), .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d937 a b d g t0 t1 t3 w h0 h3 h10 h4 h7 h6 h5 u4
  · have hh : Valid ⟨((b+(b+(b+(a+b+t0)+t1))+t3)), (((b+(b+(a+b+t0)+t1)))+(b+(b+(b+(a+b+t0)+t1))+t3)), (((((d+t0)+t1))+t3)), (((((w+t0)+t1)+((g+a+t0)))+t3)), ((((b+(a+b+t0)+t1))+b+t3)+((b+(b+(a+b+t0)+t1)))), .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d939 a b d g t0 t1 t3 w h1 h9 h0 h3 u4 h6 h5 h4 h2
  · exact d941 a b g t0 t1 t3 w h3 h5 h4 h6 c0 h1 h0
  · exact d943 a b d g t0 t1 t3 t4 w h0 h5 c0 h6 h1 h3 h4 h8 c1 c4
  · exact d945 a b g t0 t1 t3 w h5 h1 h6 h4 h0 c2 h3
  · exact t
  · exact t
  · exact d947 a b g t0 t1 t3 w h1 h6 h3 h0 h4 c0 h5
  · exact d949 a b g t0 t1 t3 w h8 c1
  · exact d951 a b g t0 t1 t3 w h8 c1


private theorem d886 (a b d g t0 t1 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (g ≤ b))
  (h3 : (g < w+a))
  (h4 : (a ≤ t0))
  (h5 : (b+t0 < w+g))
  (h6 : ((a+b+t0) ≤ t1))
  (h7 : ((g+a+t0) < (w+t0) ∨ b+(a+b+t0) < (w+t0)+(g+a+t0)))
  (h8 : (3*((w+t0)+t1)+((g+a+t0))+2*((d+t0)+t1) < 2*(b+(b+(a+b+t0)+t1)) ∨ 3*((w+t0)+t1)+((g+a+t0)) < 2*(b+(a+b+t0)+t1)))
  (tree : Walk 8 .banBoth ⟨b, (b+(b+(a+b+t0)+t1)), (((d+t0)+t1)), (((w+t0)+t1)+((g+a+t0))), ((b+(a+b+t0)+t1)), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t3,c0,c1,_,_,_,t⟩ |
    ⟨t3,f3,_,_,c2,_,_,_,t⟩ |
    ⟨t3,_,c1,_,_,_,c5,t⟩ |
    ⟨t3,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · exact d887 a b d g t0 t1 w h0 h1 h3 h4 h5 h6 h7 h8 v3 t
  · exact d908 a b d g t0 t1 w h0 h1 h3 h4 h5 h6 v3 t
  · exact d930 a b g t0 t1 w v3 c0
  · exact d932 a b d g t0 t1 t3 w c1 h5 c0 h6 h3 h1 h4 h0
  · exact d934 a b g t0 t1 w c2 v3
  · exact d935 a b d g t0 t1 t3 w h0 h1 h2 h3 h4 h5 h6 h8 v3 c1 c5 t
  · exact d953 a b g t0 t1 w c2 v3
  · exact d955 a b g t0 t1 w c0 v3
  · have hh : Valid ⟨((b+(b+(a+b+t0)+t1))), (b+(b+(b+(a+b+t0)+t1))+b), ((((d+t0)+t1))+b), ((((w+t0)+t1)+((g+a+t0)))+((b+(a+b+t0)+t1))+b), b, .forced⟩ := validOf (m := .banBothV) (n := 7) t
    obtain ⟨_,_,_,u3,_,_,_,_⟩ := hh
    exact d957 a b g t0 t1 w c1 h4 h1 u3 h6 h5 h3
  · exact d959 a b g t0 t1 w c4 v3


private theorem d851 (a b d g t0 t1 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (g ≤ b))
  (h3 : (g < w+a))
  (h4 : (a ≤ t0))
  (h5 : (b+t0 < w+g))
  (h6 : ((a+b+t0) ≤ t1))
  (h7 : (3*(w+t0)+t1+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+t1) < 2*(a+b+t0) ∨ 3*((w+t0)+t1)+2*(d+t0) < 2*(b+(a+b+t0)+(g+a+t0))))
  (h8 : ((g+a+t0) < (w+t0) ∨ b+(a+b+t0) < (w+t0)+(g+a+t0)))
  (tree : Walk 9 .banBoth ⟨b, (b+(a+b+t0)+t1), ((d+t0)+t1), ((w+t0)+t1), ((g+a+t0)), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t2,c0,c1,c2,_,_,t⟩ |
    ⟨t2,f2,c0,c1,_,_,_,_,t⟩ |
    ⟨t2,c0,_,_,_,_,c5,t⟩ |
    ⟨t2,c0,c1,_,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,_,_,c3,t⟩ |
    ⟨c0,_,_,c3,_,t⟩
  · exact d853 a b d g t0 t1 w h5 h3 c0 h6 h7 h4 h1
  · exact d855 a b d g t0 t1 w c0 h1 h3 h7 h4 h6 h5
  · exact d856 a b d g t0 t1 w h1 h3 h4 h5 h6 h7 t
  · exact d870 a b d g t0 t1 t2 w c0 h3 h5 h6 c2 h1 c1 h4
  · exact d872 a b d g t0 t1 t2 w h0 c1 h5 h6 h1 h3 c0 h4
  · exact d874 a b g t0 t1 t2 w h5 h2 c5 c0 h1
  · exact d875 a b d g t0 t1 t2 w h0 h1 h3 h4 h5 h6 c0 c1 t
  · exact d886 a b d g t0 t1 w h0 h1 h2 h3 h4 h5 h6 h8 c2 t
  · exact d961 a b d g t0 t1 w h6 h1 h3 c3 c0 h4 h5
  · exact d963 a b d g t0 t1 w c0 h3 h5 h6 c3 h4 h1


private theorem d982 (a b d g t0 t3 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a ≤ t0))
  (h3 : (b+t0 < w+g))
  (h4 : ((g+a+t0) < (w+t0)))
  (h5 : ((((a+b+t0))) ≤ t3))
  (h6 : (3*(((w+t0)+(g+a+t0)+b))+t3+2*(((d+t0)+b)) < 2*((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))) ∨ 3*((((w+t0)+(g+a+t0)+b))+t3) < 2*(((a+b+t0))+(b+(a+b+t0)+b)) ∨ 3*((((w+t0)+(g+a+t0)+b))+t3)+2*(((d+t0)+b)) < 2*((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))+b)))
  (tree : Walk 7 .banBothL ⟨((((a+b+t0))+(b+(a+b+t0)+b))), ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))+t3), ((((d+t0)+b))+t3), ((((w+t0)+(g+a+t0)+b))+t3), b, .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t4,c0,_,_,_,_,c5,t⟩ |
    ⟨t4,_,_,_,_,_,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · have hh : Valid ⟨(((((a+b+t0))+(b+(a+b+t0)+b)))), (((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))+t3)), (((((d+t0)+b))+t3)), (((((w+t0)+(g+a+t0)+b))+t3)), (b+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))+t3)), .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d984 a b d g t0 t3 w h1 h6 h4 h0 h2 h3 u4
  · have hh : Valid ⟨(((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))+t3)), (((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))+t3)), (((((d+t0)+b))+t3)), (((((w+t0)+(g+a+t0)+b))+t3)), b, .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d986 a b d g t0 t3 w h6 h4 h1 h2 h0 u4 h3
  · exact d988 a b g t0 t3 t4 w h4 h3 h0 c0 h1 h2 c5
  · exact t
  · exact d990 a b d g t0 t3 w h2 c3 h0 h5 h3
  · exact d992 a b d g t0 t3 w h0 h2 c3 h3 h5


private theorem d1005 (a b d g t0 t5 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a ≤ t0))
  (h3 : ((g+a+t0) < (w+t0)))
  (h4 : (((((w+t0)+(g+a+t0)+b))+b) < ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))))
  (h5 : ((((((a+b+t0))))) ≤ t5))
  (h6 : ((((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+t5 < (((((w+t0)+(g+a+t0)+b))+b))+(((((a+b+t0))+(b+(a+b+t0)+b))))))
  (tree : Walk 5 .banBothL ⟨((((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))), ((((((a+b+t0)))))+(((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+t5), ((((((d+t0)+b))))+t5), ((((((w+t0)+(g+a+t0)+b))+b))+t5), ((((((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0)))))+t5), .long⟩) : False := by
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
  · exact d1007 a b g t0 t5 w h3 h6 h1 h4 h5 h0 h2 c2
  · exact d1009 a b g t0 t5 w c2 h6 h5 h0 h4 h1 h3 h2
  · exact d1011 a b g t0 t5 w c0 h6 h3 h1 h0 h5 h2
  · exact d1013 a b g t0 t5 w h4 h6 h1 h2 h5 h0 h3 c4
  · exact d1015 a b g t0 t5 w h5 h0 h3 h1 c2 h6 h2
  · exact t
  · exact t
  · exact d1017 a b g t0 t5 w h0 h1 h2 h3 h5 c0 h6
  · exact d1019 a b g t0 t5 w c1 h4
  · exact d1021 a b g t0 t5 w h4 c1


private theorem d994 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a ≤ t0))
  (h3 : (b+t0 < w+g))
  (h4 : ((g+a+t0) < (w+t0)))
  (h5 : (3*(((w+t0)+(g+a+t0)+b))+b+2*(((d+t0)+b)) < 2*((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))) ∨ 3*(((w+t0)+(g+a+t0)+b))+b < 2*(((a+b+t0))+(b+(a+b+t0)+b))))
  (h6 : (((((w+t0)+(g+a+t0)+b))+b) < ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))))
  (tree : Walk 6 .banBoth ⟨(((((a+b+t0))))), (((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))), (((((d+t0)+b)))), (((((w+t0)+(g+a+t0)+b))+b)), (((((a+b+t0))+(b+(a+b+t0)+b)))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t5,c0,c1,_,_,_,t⟩ |
    ⟨t5,f5,_,_,c2,_,_,_,t⟩ |
    ⟨t5,c0,_,_,_,_,c5,t⟩ |
    ⟨t5,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · have hh : Valid ⟨((((((a+b+t0)))))), ((((((a+b+t0)))))+(((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))), ((((((d+t0)+b))))), ((((((w+t0)+(g+a+t0)+b))+b))), ((((((a+b+t0))+(b+(a+b+t0)+b))))), .long⟩ := validOf (m := .banBoth) (n := 5) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d996 a b d g t0 w h1 h0 h4 h5 u4 h2
  · have hh : Valid ⟨((((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))), ((((((a+b+t0)))))+(((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))), ((((((d+t0)+b))))), ((((((w+t0)+(g+a+t0)+b))+b))), ((((((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0)))))), .long⟩ := validOf (m := .banBoth) (n := 5) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d998 a b d g t0 w h5 h0 h4 h1 h2 u4
  · exact d1000 a b g t0 w c0 h6
  · exact d1002 a b d g t0 t5 w c1 h4 h0 h3 c0 h2 h1
  · exact d1004 a b g t0 w h6 c2
  · exact d1005 a b d g t0 t5 w h0 h1 h2 h4 h6 c0 c5 t
  · exact d1023 a b g t0 w c2 h6
  · exact d1025 a b g t0 w h6 c0
  · exact d1027 a b g t0 w h0 h1 h4 c1
  · exact d1029 a b g t0 w c4 h6


private theorem d1030 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a ≤ t0))
  (h3 : (b+t0 < w+g))
  (h4 : ((g+a+t0) < (w+t0)))
  (h5 : (((((w+t0)+(g+a+t0)+b))+b) < ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))))
  (tree : Walk 6 .banBoth ⟨(((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))), (((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))), (((((d+t0)+b)))), (((((w+t0)+(g+a+t0)+b))+b)), (((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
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
  · exact d1032 a b g t0 w c2 v3 h5
  · exact d1034 a b g t0 w h5 c2 v3
  · exact d1036 a b g t0 w h3 h0 h4 h1 h2 c0
  · exact d1038 a b g t0 w v3 h5 c4
  · exact d1040 a b g t0 w h1 h4 h3 h0 h2 c2
  · exact d1042 a b g t0 w h5 v3 c4
  · exact d1044 a b g t0 w h4 h3 h1 c2 h0 h2
  · exact d1046 a b g t0 w h4 h2 h1 c0 h3 h0
  · exact d1048 a b g t0 w c1 h5
  · exact d1050 a b g t0 w h5 c1


private theorem d1057 (a b d g t0 t4 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a ≤ t0))
  (h3 : (b+t0 < w+g))
  (h4 : ((g+a+t0) < (w+t0)))
  (h5 : (((((w+t0)+(g+a+t0)+b))+b) < ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))))
  (h6 : (((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))+t4 < ((((w+t0)+(g+a+t0)+b))+b)+((((a+b+t0))+(b+(a+b+t0)+b)))))
  (tree : Walk 6 .banBothL ⟨(((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))), (((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))+t4), (((((d+t0)+b)))+t4), (((((w+t0)+(g+a+t0)+b))+b)+t4), (((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0))))+t4), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t5,c0,c1,_,_,c4,t⟩ |
    ⟨t5,f5,_,_,c2,_,_,_,t⟩ |
    ⟨t5,_,_,_,_,_,_,t⟩ |
    ⟨t5,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨((((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))), ((((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))+t4)), ((((((d+t0)+b)))+t4)), ((((((w+t0)+(g+a+t0)+b))+b)+t4)), ((((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0))))+t4)), .long⟩ := validOf (m := .banBoth) (n := 5) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1059 a b g t0 t4 w h1 h0 h2 h6 h4 u4
  · have hh : Valid ⟨((((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))+t4)), ((((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))+(((((a+b+t0))))+((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b)))+t4)), ((((((d+t0)+b)))+t4)), ((((((w+t0)+(g+a+t0)+b))+b)+t4)), ((((((a+b+t0))+(b+(a+b+t0)+b)))+((((a+b+t0))))+t4)+(((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))))), .long⟩ := validOf (m := .banBoth) (n := 5) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1061 a b g t0 t4 w u4 h2 h0 h6 h4 h1
  · exact d1063 a b g t0 t4 w h2 h0 h1 h3 c0 h4
  · exact d1065 a b d g t0 t4 t5 w h1 h5 c0 h2 h4 h0 c1 h6 c4
  · exact d1067 a b g t0 t4 w h0 h1 h3 h2 h4 c2
  · exact t
  · exact t
  · exact d1069 a b g t0 t4 w h0 h3 h2 c0 h1 h4
  · exact d1071 a b g t0 t4 w c1 h5
  · exact d1073 a b g t0 t4 w c1 h5


private theorem d993 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a ≤ t0))
  (h3 : (b+t0 < w+g))
  (h4 : ((g+a+t0) < (w+t0)))
  (h5 : (3*(((w+t0)+(g+a+t0)+b))+b+2*(((d+t0)+b)) < 2*((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))) ∨ 3*(((w+t0)+(g+a+t0)+b))+b < 2*(((a+b+t0))+(b+(a+b+t0)+b))))
  (tree : Walk 7 .banBoth ⟨((((a+b+t0)))), ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))), ((((d+t0)+b))), ((((w+t0)+(g+a+t0)+b))+b), ((((a+b+t0))+(b+(a+b+t0)+b))), .long⟩) : False := by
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
  · exact d994 a b d g t0 w h0 h1 h2 h3 h4 h5 v3 t
  · exact d1030 a b d g t0 w h0 h1 h2 h3 h4 v3 t
  · exact d1052 a b g t0 w v3 c0
  · exact d1054 a b d g t0 t4 w h2 h3 c0 h1 c1 h4 h0
  · exact d1056 a b g t0 w v3 c2
  · exact d1057 a b d g t0 t4 w h0 h1 h2 h3 h4 v3 c5 t
  · exact d1075 a b g t0 w c2 v3
  · exact d1077 a b g t0 w v3 c0
  · exact d1079 a b g t0 w h0 h1 h4 c1
  · exact d1081 a b g t0 w v3 c4


private theorem d969 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a ≤ t0))
  (h3 : (b+t0 < w+g))
  (h4 : ((g+a+t0) < (w+t0)))
  (h5 : (3*(w+t0)+b+(g+a+t0)+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+b)+(g+a+t0) < 2*(a+b+t0)))
  (tree : Walk 8 .banBoth ⟨(((a+b+t0))), (((a+b+t0))+(b+(a+b+t0)+b)), (((d+t0)+b)), (((w+t0)+(g+a+t0)+b)), b, .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,v5,_,_⟩,next⟩ := tree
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
  · exact d971 a b g t0 w h4 c0 h0 h1
  · exact d973 a b g t0 w c0 h1 h4 h0
  · have hh : Valid ⟨((((a+b+t0))+(b+(a+b+t0)+b))), ((((a+b+t0)))+(((a+b+t0))+(b+(a+b+t0)+b))), ((((d+t0)+b))), ((((w+t0)+(g+a+t0)+b))), b, .short⟩ := validOf (m := .banBoth) (n := 7) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d975 a b d g t0 w v5 h1 u4 h4 h5 h0 h2
  · exact d977 a b g t0 w h0 h4 c2 h1
  · exact d979 a b d g t0 t3 w c1 h2 h0 h3 c0 h1 h4
  · exact d981 a b g t0 w h1 h0 c2 h4
  · exact d982 a b d g t0 t3 w h0 h1 h2 h3 h4 c0 c1 t
  · exact d993 a b d g t0 w h0 h1 h2 h3 h4 c2 t
  · exact d1083 a b g t0 w h4 h0 c0 h1
  · exact d1085 a b g t0 w h4 h1 h0 c0


private theorem d968 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a ≤ t0))
  (h3 : (b+t0 < w+g))
  (h4 : ((g+a+t0) < (w+t0)))
  (h5 : (3*(w+t0)+b+(g+a+t0)+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+b)+(g+a+t0) < 2*(a+b+t0)))
  (tree : Walk 9 .banBothV ⟨((a+b+t0)), (b+(a+b+t0)+b), ((d+t0)+b), ((w+t0)+(g+a+t0)+b), b, .forced⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t2,c0,c1,_,_,_,t⟩ |
    ⟨t2,c0,_,_,_,_,c5,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · exact d969 a b d g t0 w h0 h1 h2 h3 h4 h5 t
  · exact t
  · exact d1087 a b d g t0 t2 w c0 c1 h4 h3 h1 h2 h0
  · exact d1089 a b g t0 t2 w h4 h1 c0 c5 h0
  · exact d1091 a b d g t0 w h0 h4 h3 h1 h2 c3
  · exact d1093 a b d g t0 w c3 h3 h1 h0 h2 h4


private theorem d720 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (g ≤ b))
  (h3 : (g < w+a))
  (h4 : (a ≤ t0))
  (h5 : (b+t0 < w+g))
  (tree : Walk 10 .banBothL ⟨b, (a+b+t0), (d+t0), (w+t0), (g+a+t0), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t1,c0,c1,_,_,c4,t⟩ |
    ⟨t1,f1,_,_,c2,_,_,_,t⟩ |
    ⟨t1,_,_,_,_,_,_,t⟩ |
    ⟨t1,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,c3,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · exact d721 a b d g t0 w h0 h1 h2 h3 h5 t
  · exact d828 a b d g t0 w h0 h1 h3 h5 t
  · exact d850 a b g t0 w h4 h5 h0 h1 c0
  · exact d851 a b d g t0 t1 w h0 h1 h2 h3 h4 h5 c0 c1 c4 t
  · exact d965 a b g t0 w h1 h4 h0 h5 c2
  · exact t
  · exact t
  · exact d967 a b g t0 w h5 h4 h1 h0 c0
  · exact d968 a b d g t0 w h0 h1 h4 h5 c1 c3 t
  · exact d1095 a b g t0 w c4 h5 h1 h0 h4


private theorem d1118 (a b d g t0 t2 t4 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (a+g < w))
  (h4 : ((b+(a+b+t0)) ≤ t2))
  (h5 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (h6 : (b ≤ t4))
  (h7 : (3*((((w+t0))+t2))+t4+2*((((d+t0))+t2)) < 2*(b+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+t4) < 2*(b+(b+(b+(a+b+t0))+t2)) ∨ 3*(((((w+t0))+t2))+t4)+2*((((d+t0))+t2)) < 2*(b+(b+(b+(b+(a+b+t0))+t2))+(((g+(a+b+t0)))))))
  (tree : Walk 6 .banBothL ⟨((b+(b+(b+(a+b+t0))+t2))), (b+(b+(b+(b+(a+b+t0))+t2))+t4), (((((d+t0))+t2))+t4), (((((w+t0))+t2))+t4), ((((g+(a+b+t0))))), .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t5,c0,_,_,_,_,c5,t⟩ |
    ⟨t5,_,_,_,_,_,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · have hh : Valid ⟨(((b+(b+(b+(a+b+t0))+t2)))), (((b+(b+(b+(a+b+t0))+t2)))+(b+(b+(b+(b+(a+b+t0))+t2))+t4)), ((((((d+t0))+t2))+t4)), ((((((w+t0))+t2))+t4)), (((((g+(a+b+t0)))))+(b+(b+(b+(b+(a+b+t0))+t2))+t4)), .long⟩ := validOf (m := .banBoth) (n := 5) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1120 a b d g t0 t2 t4 w h3 h5 h0 h2 h7 h4 h1 u4
  · have hh : Valid ⟨((b+(b+(b+(b+(a+b+t0))+t2))+t4)), (((b+(b+(b+(a+b+t0))+t2)))+(b+(b+(b+(b+(a+b+t0))+t2))+t4)), ((((((d+t0))+t2))+t4)), ((((((w+t0))+t2))+t4)), (((((g+(a+b+t0)))))), .long⟩ := validOf (m := .banBoth) (n := 5) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1122 a b d g t0 t2 t4 w h5 h1 h0 h7 u4 h2 h4 h3
  · exact d1124 a b g t0 t2 t4 t5 w c0 h4 h5 h3 h2 h0 h1 c5
  · exact t
  · exact d1126 a b d g t0 t2 t4 w c3 h0 h4 h1 h3 h5 h6
  · exact d1128 a b d g t0 t2 t4 w h6 h0 h1 h4 c3 h3 h5


private theorem d1144 (a b d g t0 t2 t9 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (3*w+t0+2*d < 2*(a+b) ∨ 3*(w+t0) < 2*b ∨ 3*(w+t0)+2*d < 2*(a+b+g)))
  (h4 : (a+g < w))
  (h5 : ((b+(a+b+t0)) ≤ t2))
  (h6 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (h7 : ((((((w+t0))+t2))+(((g+(a+b+t0))))) < (b+(b+(b+(b+(a+b+t0))+t2)))))
  (h8 : (3*(((((((((w+t0))+t2))+(((g+(a+b+t0)))))))))+t9+2*(((((((((d+t0))+t2))))))) < 2*(b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))))) ∨ 3*((((((((((w+t0))+t2))+(((g+(a+b+t0)))))))))+t9) < 2*(b+(b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2))))))) ∨ 3*((((((((((w+t0))+t2))+(((g+(a+b+t0)))))))))+t9)+2*(((((((((d+t0))+t2))))))) < 2*(b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))))+((((((b+(b+(b+(a+b+t0))+t2))))))))))
  (h9 : ((b+(b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))))+t9 < (((((((((w+t0))+t2))+(((g+(a+b+t0)))))))))+((((((b+(b+(b+(a+b+t0))+t2)))))))))
  (tree : Walk 1 .banBothL ⟨((b+(b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))))), (b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))))+t9), ((((((((((d+t0))+t2)))))))+t9), ((((((((((w+t0))+t2))+(((g+(a+b+t0)))))))))+t9), (((((((b+(b+(b+(a+b+t0))+t2)))))))+b+t9), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t10,c0,c1,_,_,c4,t⟩ |
    ⟨t10,f10,_,_,c2,_,_,_,t⟩ |
    ⟨t10,_,_,_,_,_,_,t⟩ |
    ⟨t10,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨(((b+(b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2))))))))), (((b+(b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2))))))))+(b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))))+t9)), (((((((((((d+t0))+t2)))))))+t9)), (((((((((((w+t0))+t2))+(((g+(a+b+t0)))))))))+t9)), ((((((((b+(b+(b+(a+b+t0))+t2)))))))+b+t9)), .long⟩ := validOf (m := .banBoth) (n := 0) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1146 a b d g t0 t2 t9 w h2 h0 h3 h4 h1 h9 h6 h8 u4
  · have hh : Valid ⟨((b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))))+t9)), (((b+(b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2))))))))+(b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))))+t9)), (((((((((((d+t0))+t2)))))))+t9)), (((((((((((w+t0))+t2))+(((g+(a+b+t0)))))))))+t9)), ((((((((b+(b+(b+(a+b+t0))+t2)))))))+b+t9)+((b+(b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2))))))))), .long⟩ := validOf (m := .banBoth) (n := 0) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1148 a b d g t0 t2 t9 w h2 h6 h1 h8 h0 h3 h4 h9 u4
  · exact d1150 a b g t0 t2 t9 w h4 h6 h1 h0 c0 h2 h5
  · exact d1152 a b d g t0 t10 t2 t9 w h9 h6 h2 c0 h0 h7 c1 h3 h4 h1 c4
  · exact d1154 a b g t0 t2 t9 w c2 h0 h1 h6 h2 h4 h5
  · exact t
  · exact t
  · exact d1156 a b g t0 t2 t9 w h6 h0 h5 h4 h2 h1 c0
  · exact d1158 a b g t0 t2 t9 w h7 c1
  · exact d1160 a b g t0 t2 t9 w h7 c1


private theorem d1133 (a b d g t0 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (3*w+t0+2*d < 2*(a+b) ∨ 3*(w+t0) < 2*b ∨ 3*(w+t0)+2*d < 2*(a+b+g)))
  (h4 : (a+g < w))
  (h5 : ((b+(a+b+t0)) ≤ t2))
  (h6 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (h7 : (3*((((w+t0))+t2))+(((g+(a+b+t0))))+2*((((d+t0))+t2)) < 2*(b+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*((((w+t0))+t2))+(((g+(a+b+t0)))) < 2*(b+(b+(b+(a+b+t0))+t2))))
  (h8 : ((((((w+t0))+t2))+(((g+(a+b+t0))))) < (b+(b+(b+(b+(a+b+t0))+t2)))))
  (tree : Walk 2 .banBoth ⟨b, (b+(b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2))))))), (((((((((d+t0))+t2))))))), (((((((((w+t0))+t2))+(((g+(a+b+t0))))))))), ((((((b+(b+(b+(a+b+t0))+t2))))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t9,c0,c1,_,_,_,t⟩ |
    ⟨t9,f9,_,_,c2,_,_,_,t⟩ |
    ⟨t9,_,c1,_,_,_,c5,t⟩ |
    ⟨t9,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · have hh : Valid ⟨b, (b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))))), ((((((((((d+t0))+t2)))))))), ((((((((((w+t0))+t2))+(((g+(a+b+t0)))))))))), (((((((b+(b+(b+(a+b+t0))+t2)))))))), .long⟩ := validOf (m := .banBoth) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1135 a b d g t0 t2 w h0 h3 h5 h2 h4 h1 h6 h7 u4
  · have hh : Valid ⟨((b+(b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))))), (b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))))), ((((((((((d+t0))+t2)))))))), ((((((((((w+t0))+t2))+(((g+(a+b+t0)))))))))), (((((((b+(b+(b+(a+b+t0))+t2)))))))+b), .long⟩ := validOf (m := .banBoth) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1137 a b d g t0 t2 w h6 h0 h5 h2 h3 h7 h4 h1 u4
  · exact d1139 a b g t0 t2 w h8 c0
  · exact d1141 a b d g t0 t2 t9 w h2 h5 h6 c1 c0 h0 h4 h1
  · exact d1143 a b g t0 t2 w h8 c2
  · exact d1144 a b d g t0 t2 t9 w h0 h1 h2 h3 h4 h5 h6 h8 c1 c5 t
  · exact d1162 a b g t0 t2 w c2 h8
  · exact d1164 a b g t0 t2 w c0 h8
  · have hh : Valid ⟨((b+(b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))))), (b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))))+b), ((((((((((d+t0))+t2)))))))+b), ((((((((((w+t0))+t2))+(((g+(a+b+t0)))))))))+((((((b+(b+(b+(a+b+t0))+t2)))))))+b), b, .forced⟩ := validOf (m := .banBothV) (n := 1) t
    obtain ⟨_,_,_,u3,_,_,_,_⟩ := hh
    exact d1166 a b g t0 t2 w h1 c1 h0 h5 h4 h2 u3
  · exact d1168 a b g t0 t2 w h8 c4


private theorem d1169 (a b d g t0 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (a+g < w))
  (h4 : ((b+(a+b+t0)) ≤ t2))
  (h5 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (h6 : ((((((w+t0))+t2))+(((g+(a+b+t0))))) < (b+(b+(b+(b+(a+b+t0))+t2)))))
  (tree : Walk 2 .banBoth ⟨((b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2))))))), (b+(b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2))))))), (((((((((d+t0))+t2))))))), (((((((((w+t0))+t2))+(((g+(a+b+t0))))))))), ((((((b+(b+(b+(a+b+t0))+t2))))))+b), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t9,_,_,_,_,c4,t⟩ |
    ⟨t9,f9,_,_,c2,_,_,_,t⟩ |
    ⟨t9,_,_,_,_,c4,_,t⟩ |
    ⟨t9,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d1171 a b g t0 t2 w h1 h6 h0 c2 h3 h2
  · exact d1173 a b g t0 t2 w h1 h3 h6 c2 h2 h0
  · exact d1175 a b g t0 t2 w h3 c0 h5 h1 h4 h2 h0
  · exact d1177 a b g t0 t2 w c4 h0 h2 h6 h3 h1
  · exact d1179 a b g t0 t2 w h3 h5 h4 h2 h1 h0 c2
  · exact d1181 a b g t0 t2 w h3 h1 h2 h0 h6 c4
  · exact d1183 a b g t0 t2 w h4 h1 h5 h3 h0 c2 h2
  · exact d1185 a b g t0 t2 w h0 h5 c0 h3 h4 h1 h2
  · exact d1187 a b g t0 t2 w h6 c1
  · exact d1189 a b g t0 t2 w h6 c1


private theorem d1196 (a b d g t0 t2 t8 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (3*w+t0+2*d < 2*(a+b) ∨ 3*(w+t0) < 2*b ∨ 3*(w+t0)+2*d < 2*(a+b+g)))
  (h4 : (a+g < w))
  (h5 : ((b+(a+b+t0)) ≤ t2))
  (h6 : (3*((w+t0))+t2+2*((d+t0)) < 2*(b+(b+(a+b+t0))) ∨ 3*(((w+t0))+t2) < 2*(b+(a+b+t0)) ∨ 3*(((w+t0))+t2)+2*((d+t0)) < 2*(b+(b+(a+b+t0))+(g+(a+b+t0)))))
  (h7 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (h8 : ((((((w+t0))+t2))+(((g+(a+b+t0))))) < (b+(b+(b+(b+(a+b+t0))+t2)))))
  (h9 : ((b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2))))))+t8 < ((((((((w+t0))+t2))+(((g+(a+b+t0))))))))+(((((b+(b+(b+(a+b+t0))+t2))))))))
  (tree : Walk 2 .banBothL ⟨((b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2))))))), (b+(b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2))))))+t8), (((((((((d+t0))+t2))))))+t8), (((((((((w+t0))+t2))+(((g+(a+b+t0))))))))+t8), ((((((b+(b+(b+(a+b+t0))+t2))))))+b+t8), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t9,c0,c1,_,_,c4,t⟩ |
    ⟨t9,f9,_,_,c2,_,_,_,t⟩ |
    ⟨t9,_,_,_,_,_,_,t⟩ |
    ⟨t9,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨(((b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))))), (((b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))))+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2))))))+t8)), ((((((((((d+t0))+t2))))))+t8)), ((((((((((w+t0))+t2))+(((g+(a+b+t0))))))))+t8)), (((((((b+(b+(b+(a+b+t0))+t2))))))+b+t8)), .long⟩ := validOf (m := .banBoth) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1198 a b d g t0 t2 t8 w h6 h2 h0 h3 h7 h1 h4 h9 u4
  · have hh : Valid ⟨((b+(b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2))))))+t8)), (((b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))))+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2))))))+t8)), ((((((((((d+t0))+t2))))))+t8)), ((((((((((w+t0))+t2))+(((g+(a+b+t0))))))))+t8)), (((((((b+(b+(b+(a+b+t0))+t2))))))+b+t8)+((b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))))), .long⟩ := validOf (m := .banBoth) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1200 a b d g t0 t2 t8 w h9 h1 h4 u4 h3 h7 h2 h0 h6
  · exact d1202 a b g t0 t2 t8 w h0 h4 h2 h7 h1 h5 c0
  · exact d1204 a b d g t0 t2 t8 t9 w h2 h8 h4 h7 c1 h3 c0 h0 h9 h1 c4
  · exact d1206 a b g t0 t2 t8 w h1 h0 h7 h2 h4 c2 h5
  · exact t
  · exact t
  · exact d1208 a b g t0 t2 t8 w h1 h5 h7 h4 h2 c0 h0
  · exact d1210 a b g t0 t2 t8 w h8 c1
  · exact d1212 a b g t0 t2 t8 w c1 h8


private theorem d1132 (a b d g t0 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (3*w+t0+2*d < 2*(a+b) ∨ 3*(w+t0) < 2*b ∨ 3*(w+t0)+2*d < 2*(a+b+g)))
  (h4 : (a+g < w))
  (h5 : ((b+(a+b+t0)) ≤ t2))
  (h6 : (3*((w+t0))+t2+2*((d+t0)) < 2*(b+(b+(a+b+t0))) ∨ 3*(((w+t0))+t2) < 2*(b+(a+b+t0)) ∨ 3*(((w+t0))+t2)+2*((d+t0)) < 2*(b+(b+(a+b+t0))+(g+(a+b+t0)))))
  (h7 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (h8 : (3*((((w+t0))+t2))+(((g+(a+b+t0))))+2*((((d+t0))+t2)) < 2*(b+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*((((w+t0))+t2))+(((g+(a+b+t0)))) < 2*(b+(b+(b+(a+b+t0))+t2))))
  (h9 : ((((((w+t0))+t2))+(((g+(a+b+t0))))) < (b+(b+(b+(b+(a+b+t0))+t2)))))
  (tree : Walk 3 .banBoth ⟨b, (b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))), ((((((((d+t0))+t2)))))), ((((((((w+t0))+t2))+(((g+(a+b+t0)))))))), (((((b+(b+(b+(a+b+t0))+t2)))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t8,c0,c1,_,_,_,t⟩ |
    ⟨t8,f8,_,_,c2,_,_,_,t⟩ |
    ⟨t8,_,_,_,_,_,c5,t⟩ |
    ⟨t8,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · exact d1133 a b d g t0 t2 w h0 h1 h2 h3 h4 h5 h7 h8 h9 t
  · exact d1169 a b d g t0 t2 w h0 h1 h2 h4 h5 h7 h9 t
  · exact d1191 a b g t0 t2 w h9 c0
  · exact d1193 a b d g t0 t2 t8 w c1 h5 h7 h1 h4 c0 h2 h0
  · exact d1195 a b g t0 t2 w h9 c2
  · exact d1196 a b d g t0 t2 t8 w h0 h1 h2 h3 h4 h5 h6 h7 h9 c5 t
  · exact d1214 a b g t0 t2 w h9 c2
  · exact d1216 a b g t0 t2 w c0 h9
  · have hh : Valid ⟨((b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2))))))), (b+(b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2))))))+b), (((((((((d+t0))+t2))))))+b), (((((((((w+t0))+t2))+(((g+(a+b+t0))))))))+(((((b+(b+(b+(a+b+t0))+t2))))))+b), b, .forced⟩ := validOf (m := .banBothV) (n := 2) t
    obtain ⟨_,_,_,u3,_,_,_,_⟩ := hh
    exact d1218 a b g t0 t2 w h4 c1 u3 h1 h5 h2 h0
  · exact d1220 a b g t0 t2 w h9 c4


private theorem d1221 (a b d g t0 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (a+g < w))
  (h4 : ((b+(a+b+t0)) ≤ t2))
  (h5 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (h6 : ((((((w+t0))+t2))+(((g+(a+b+t0))))) < (b+(b+(b+(b+(a+b+t0))+t2)))))
  (tree : Walk 3 .banBoth ⟨((b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))), (b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))), ((((((((d+t0))+t2)))))), ((((((((w+t0))+t2))+(((g+(a+b+t0)))))))), (((((b+(b+(b+(a+b+t0))+t2)))))+b), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t8,_,_,_,_,c4,t⟩ |
    ⟨t8,f8,_,_,c2,_,_,_,t⟩ |
    ⟨t8,_,_,_,_,c4,_,t⟩ |
    ⟨t8,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d1223 a b g t0 t2 w h1 h2 c2 h0 h3 h6
  · exact d1225 a b g t0 t2 w c2 h0 h2 h6 h1 h3
  · exact d1227 a b g t0 t2 w h0 h1 h5 h4 h3 h2 c0
  · exact d1229 a b g t0 t2 w c4 h1 h0 h3 h2 h6
  · exact d1231 a b g t0 t2 w h4 c2 h5 h3 h2 h1 h0
  · exact d1233 a b g t0 t2 w h2 h0 h3 c4 h1 h6
  · exact d1235 a b g t0 t2 w h5 h2 h3 c2 h0 h4 h1
  · exact d1237 a b g t0 t2 w h4 h2 h1 h0 c0 h3 h5
  · exact d1239 a b g t0 t2 w h6 c1
  · exact d1241 a b g t0 t2 w c1 h6


private theorem d1248 (a b d g t0 t2 t7 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (3*w+t0+2*d < 2*(a+b) ∨ 3*(w+t0) < 2*b ∨ 3*(w+t0)+2*d < 2*(a+b+g)))
  (h4 : (a+g < w))
  (h5 : ((b+(a+b+t0)) ≤ t2))
  (h6 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (h7 : ((((((w+t0))+t2))+(((g+(a+b+t0))))) < (b+(b+(b+(b+(a+b+t0))+t2)))))
  (h8 : (3*(((((((w+t0))+t2))+(((g+(a+b+t0)))))))+t7+2*(((((((d+t0))+t2))))) < 2*(b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))) ∨ 3*((((((((w+t0))+t2))+(((g+(a+b+t0)))))))+t7) < 2*(b+(b+(b+(b+(b+(b+(a+b+t0))+t2))))) ∨ 3*((((((((w+t0))+t2))+(((g+(a+b+t0)))))))+t7)+2*(((((((d+t0))+t2))))) < 2*(b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))+((((b+(b+(b+(a+b+t0))+t2))))))))
  (h9 : ((b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))+t7 < (((((((w+t0))+t2))+(((g+(a+b+t0)))))))+((((b+(b+(b+(a+b+t0))+t2)))))))
  (tree : Walk 3 .banBothL ⟨((b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))), (b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))+t7), ((((((((d+t0))+t2)))))+t7), ((((((((w+t0))+t2))+(((g+(a+b+t0)))))))+t7), (((((b+(b+(b+(a+b+t0))+t2)))))+b+t7), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t8,_,_,_,_,c4,t⟩ |
    ⟨t8,f8,_,_,c2,_,_,_,t⟩ |
    ⟨t8,_,_,_,_,_,_,t⟩ |
    ⟨t8,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨(((b+(b+(b+(b+(b+(b+(a+b+t0))+t2))))))), (((b+(b+(b+(b+(b+(b+(a+b+t0))+t2))))))+(b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))+t7)), (((((((((d+t0))+t2)))))+t7)), (((((((((w+t0))+t2))+(((g+(a+b+t0)))))))+t7)), ((((((b+(b+(b+(a+b+t0))+t2)))))+b+t7)), .long⟩ := validOf (m := .banBoth) (n := 2) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1250 a b d g t0 t2 t7 w h3 h8 h6 h0 h1 h9 h2 h4 u4
  · have hh : Valid ⟨((b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))+t7)), (((b+(b+(b+(b+(b+(b+(a+b+t0))+t2))))))+(b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))+t7)), (((((((((d+t0))+t2)))))+t7)), (((((((((w+t0))+t2))+(((g+(a+b+t0)))))))+t7)), ((((((b+(b+(b+(a+b+t0))+t2)))))+b+t7)+((b+(b+(b+(b+(b+(b+(a+b+t0))+t2))))))), .long⟩ := validOf (m := .banBoth) (n := 2) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1252 a b d g t0 t2 t7 w h4 h3 h9 h0 h2 h8 u4 h1 h6
  · exact d1254 a b g t0 t2 t7 w h0 c0 h1 h4 h6 h2 h5
  · exact d1256 a b d g t0 t2 t7 w h0 h6 h4 h9 h1 h2 h7 h3 h8 c4
  · exact d1258 a b g t0 t2 t7 w h4 h0 h6 h1 c2 h2 h5
  · exact t
  · exact t
  · exact d1260 a b g t0 t2 t7 w h0 h2 h5 c0 h1 h6 h4
  · exact d1262 a b g t0 t2 t7 w h7 c1
  · exact d1264 a b g t0 t2 t7 w c1 h7


private theorem d1131 (a b d g t0 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (3*w+t0+2*d < 2*(a+b) ∨ 3*(w+t0) < 2*b ∨ 3*(w+t0)+2*d < 2*(a+b+g)))
  (h4 : (a+g < w))
  (h5 : ((b+(a+b+t0)) ≤ t2))
  (h6 : (3*((w+t0))+t2+2*((d+t0)) < 2*(b+(b+(a+b+t0))) ∨ 3*(((w+t0))+t2) < 2*(b+(a+b+t0)) ∨ 3*(((w+t0))+t2)+2*((d+t0)) < 2*(b+(b+(a+b+t0))+(g+(a+b+t0)))))
  (h7 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (h8 : (3*((((w+t0))+t2))+(((g+(a+b+t0))))+2*((((d+t0))+t2)) < 2*(b+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*((((w+t0))+t2))+(((g+(a+b+t0)))) < 2*(b+(b+(b+(a+b+t0))+t2))))
  (h9 : ((((((w+t0))+t2))+(((g+(a+b+t0))))) < (b+(b+(b+(b+(a+b+t0))+t2)))))
  (tree : Walk 4 .banBoth ⟨b, (b+(b+(b+(b+(b+(b+(a+b+t0))+t2))))), (((((((d+t0))+t2))))), (((((((w+t0))+t2))+(((g+(a+b+t0))))))), ((((b+(b+(b+(a+b+t0))+t2))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t7,c0,c1,_,_,_,t⟩ |
    ⟨t7,f7,_,_,c2,_,_,_,t⟩ |
    ⟨t7,_,c1,_,_,_,c5,t⟩ |
    ⟨t7,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · exact d1132 a b d g t0 t2 w h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 t
  · exact d1221 a b d g t0 t2 w h0 h1 h2 h4 h5 h7 h9 t
  · exact d1243 a b g t0 t2 w h9 c0
  · exact d1245 a b d g t0 t2 t7 w h2 h1 h4 h0 c1 h5 c0 h7
  · exact d1247 a b g t0 t2 w c2 h9
  · exact d1248 a b d g t0 t2 t7 w h0 h1 h2 h3 h4 h5 h7 h9 c1 c5 t
  · exact d1266 a b g t0 t2 w h9 c2
  · exact d1268 a b g t0 t2 w c0 h9
  · have hh : Valid ⟨((b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))), (b+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2)))))+b), ((((((((d+t0))+t2)))))+b), ((((((((w+t0))+t2))+(((g+(a+b+t0)))))))+((((b+(b+(b+(a+b+t0))+t2)))))+b), b, .forced⟩ := validOf (m := .banBothV) (n := 3) t
    obtain ⟨_,_,_,u3,_,_,_,_⟩ := hh
    exact d1270 a b g t0 t2 w h0 c1 u3 h5 h2 h4 h1
  · exact d1272 a b g t0 t2 w h9 c4


private theorem d1273 (a b d g t0 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (a+g < w))
  (h4 : ((b+(a+b+t0)) ≤ t2))
  (h5 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (h6 : ((((((w+t0))+t2))+(((g+(a+b+t0))))) < (b+(b+(b+(b+(a+b+t0))+t2)))))
  (tree : Walk 4 .banBoth ⟨((b+(b+(b+(b+(b+(a+b+t0))+t2))))), (b+(b+(b+(b+(b+(b+(a+b+t0))+t2))))), (((((((d+t0))+t2))))), (((((((w+t0))+t2))+(((g+(a+b+t0))))))), ((((b+(b+(b+(a+b+t0))+t2))))+b), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t7,_,_,_,_,c4,t⟩ |
    ⟨t7,f7,_,_,c2,_,_,_,t⟩ |
    ⟨t7,_,_,_,_,c4,_,t⟩ |
    ⟨t7,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d1275 a b g t0 t2 w h0 h2 h1 c2 h3 h6
  · exact d1277 a b g t0 t2 w c2 h1 h3 h2 h6 h0
  · exact d1279 a b g t0 t2 w h4 h2 h0 h3 h1 h5 c0
  · exact d1281 a b g t0 t2 w c4 h1 h2 h3 h6 h0
  · exact d1283 a b g t0 t2 w h3 h5 c2 h1 h2 h4 h0
  · exact d1285 a b g t0 t2 w h0 h3 c4 h6 h1 h2
  · exact d1287 a b g t0 t2 w c2 h0 h1 h4 h2 h5 h3
  · exact d1289 a b g t0 t2 w h3 c0 h4 h1 h5 h2 h0
  · exact d1291 a b g t0 t2 w h6 c1
  · exact d1293 a b g t0 t2 w c1 h6


private theorem d1300 (a b d g t0 t2 t6 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (3*w+t0+2*d < 2*(a+b) ∨ 3*(w+t0) < 2*b ∨ 3*(w+t0)+2*d < 2*(a+b+g)))
  (h4 : (a+g < w))
  (h5 : ((b+(a+b+t0)) ≤ t2))
  (h6 : (3*((w+t0))+t2+2*((d+t0)) < 2*(b+(b+(a+b+t0))) ∨ 3*(((w+t0))+t2) < 2*(b+(a+b+t0)) ∨ 3*(((w+t0))+t2)+2*((d+t0)) < 2*(b+(b+(a+b+t0))+(g+(a+b+t0)))))
  (h7 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (h8 : ((((((w+t0))+t2))+(((g+(a+b+t0))))) < (b+(b+(b+(b+(a+b+t0))+t2)))))
  (h9 : ((b+(b+(b+(b+(b+(a+b+t0))+t2))))+t6 < ((((((w+t0))+t2))+(((g+(a+b+t0))))))+(((b+(b+(b+(a+b+t0))+t2))))))
  (tree : Walk 4 .banBothL ⟨((b+(b+(b+(b+(b+(a+b+t0))+t2))))), (b+(b+(b+(b+(b+(b+(a+b+t0))+t2))))+t6), (((((((d+t0))+t2))))+t6), (((((((w+t0))+t2))+(((g+(a+b+t0))))))+t6), ((((b+(b+(b+(a+b+t0))+t2))))+b+t6), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t7,c0,c1,_,_,c4,t⟩ |
    ⟨t7,f7,_,_,c2,_,_,_,t⟩ |
    ⟨t7,_,_,_,_,_,_,t⟩ |
    ⟨t7,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨(((b+(b+(b+(b+(b+(a+b+t0))+t2)))))), (((b+(b+(b+(b+(b+(a+b+t0))+t2)))))+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2))))+t6)), ((((((((d+t0))+t2))))+t6)), ((((((((w+t0))+t2))+(((g+(a+b+t0))))))+t6)), (((((b+(b+(b+(a+b+t0))+t2))))+b+t6)), .long⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1302 a b d g t0 t2 t6 w h7 h0 h4 h2 h1 h3 h6 h9 u4
  · have hh : Valid ⟨((b+(b+(b+(b+(b+(b+(a+b+t0))+t2))))+t6)), (((b+(b+(b+(b+(b+(a+b+t0))+t2)))))+(b+(b+(b+(b+(b+(b+(a+b+t0))+t2))))+t6)), ((((((((d+t0))+t2))))+t6)), ((((((((w+t0))+t2))+(((g+(a+b+t0))))))+t6)), (((((b+(b+(b+(a+b+t0))+t2))))+b+t6)+((b+(b+(b+(b+(b+(a+b+t0))+t2)))))), .long⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1304 a b d g t0 t2 t6 w h9 h0 u4 h1 h6 h7 h4 h2 h3
  · exact d1306 a b g t0 t2 t6 w h1 h2 c0 h0 h7 h4 h5
  · exact d1308 a b d g t0 t2 t6 t7 w h1 h5 h2 h7 h4 c1 h0 c0 h8 c4
  · exact d1310 a b g t0 t2 t6 w h4 h0 h2 h7 h1 h5 c2
  · exact t
  · exact t
  · exact d1312 a b g t0 t2 t6 w h1 h7 h4 h5 h0 h2 c0
  · exact d1314 a b g t0 t2 t6 w h8 c1
  · exact d1316 a b g t0 t2 t6 w c1 h8


private theorem d1130 (a b d g t0 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (3*w+t0+2*d < 2*(a+b) ∨ 3*(w+t0) < 2*b ∨ 3*(w+t0)+2*d < 2*(a+b+g)))
  (h4 : (a+g < w))
  (h5 : ((b+(a+b+t0)) ≤ t2))
  (h6 : (3*((w+t0))+t2+2*((d+t0)) < 2*(b+(b+(a+b+t0))) ∨ 3*(((w+t0))+t2) < 2*(b+(a+b+t0)) ∨ 3*(((w+t0))+t2)+2*((d+t0)) < 2*(b+(b+(a+b+t0))+(g+(a+b+t0)))))
  (h7 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (h8 : (3*((((w+t0))+t2))+(((g+(a+b+t0))))+2*((((d+t0))+t2)) < 2*(b+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*((((w+t0))+t2))+(((g+(a+b+t0)))) < 2*(b+(b+(b+(a+b+t0))+t2))))
  (h9 : ((((((w+t0))+t2))+(((g+(a+b+t0))))) < (b+(b+(b+(b+(a+b+t0))+t2)))))
  (tree : Walk 5 .banBoth ⟨b, (b+(b+(b+(b+(b+(a+b+t0))+t2)))), ((((((d+t0))+t2)))), ((((((w+t0))+t2))+(((g+(a+b+t0)))))), (((b+(b+(b+(a+b+t0))+t2)))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t6,c0,c1,_,_,_,t⟩ |
    ⟨t6,f6,_,_,c2,_,_,_,t⟩ |
    ⟨t6,_,_,_,_,_,c5,t⟩ |
    ⟨t6,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · exact d1131 a b d g t0 t2 w h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 t
  · exact d1273 a b d g t0 t2 w h0 h1 h2 h4 h5 h7 h9 t
  · exact d1295 a b g t0 t2 w c0 h9
  · exact d1297 a b d g t0 t2 t6 w h4 h7 h1 c1 h5 h2 c0 h0
  · exact d1299 a b g t0 t2 w c2 h9
  · exact d1300 a b d g t0 t2 t6 w h0 h1 h2 h3 h4 h5 h6 h7 h9 c5 t
  · exact d1318 a b g t0 t2 w h9 c2
  · exact d1320 a b g t0 t2 w c0 h9
  · have hh : Valid ⟨((b+(b+(b+(b+(b+(a+b+t0))+t2))))), (b+(b+(b+(b+(b+(b+(a+b+t0))+t2))))+b), (((((((d+t0))+t2))))+b), (((((((w+t0))+t2))+(((g+(a+b+t0))))))+(((b+(b+(b+(a+b+t0))+t2))))+b), b, .forced⟩ := validOf (m := .banBothV) (n := 4) t
    obtain ⟨_,_,_,u3,_,_,_,_⟩ := hh
    exact d1322 a b g t0 t2 w h1 h0 h5 c1 h4 u3 h2
  · exact d1324 a b g t0 t2 w h9 c4


private theorem d1325 (a b d g t0 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (a+g < w))
  (h4 : ((b+(a+b+t0)) ≤ t2))
  (h5 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (h6 : ((((((w+t0))+t2))+(((g+(a+b+t0))))) < (b+(b+(b+(b+(a+b+t0))+t2)))))
  (tree : Walk 5 .banBoth ⟨((b+(b+(b+(b+(a+b+t0))+t2)))), (b+(b+(b+(b+(b+(a+b+t0))+t2)))), ((((((d+t0))+t2)))), ((((((w+t0))+t2))+(((g+(a+b+t0)))))), (((b+(b+(b+(a+b+t0))+t2)))+b), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t6,_,_,_,_,c4,t⟩ |
    ⟨t6,f6,_,_,c2,_,_,_,t⟩ |
    ⟨t6,_,_,_,_,c4,_,t⟩ |
    ⟨t6,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d1327 a b g t0 t2 w c2 h6 v3
  · exact d1329 a b g t0 t2 w h6 v3 c2
  · exact d1331 a b g t0 t2 w h1 h2 h3 c0 h4 h5 h0
  · exact d1333 a b g t0 t2 w c4 h6 v3
  · exact d1335 a b g t0 t2 w h5 c2 h0 h2 h4 h1 h3
  · exact d1337 a b g t0 t2 w c4 v3 h6
  · exact d1339 a b g t0 t2 w h0 h3 h2 c2 h4 h5 h1
  · exact d1341 a b g t0 t2 w h2 c0 h3 h4 h0 h5 h1
  · exact d1343 a b g t0 t2 w c1 h6
  · exact d1345 a b g t0 t2 w h6 c1


private theorem d1352 (a b d g t0 t2 t5 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (3*w+t0+2*d < 2*(a+b) ∨ 3*(w+t0) < 2*b ∨ 3*(w+t0)+2*d < 2*(a+b+g)))
  (h4 : (a+g < w))
  (h5 : ((b+(a+b+t0)) ≤ t2))
  (h6 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (h7 : ((((((w+t0))+t2))+(((g+(a+b+t0))))) < (b+(b+(b+(b+(a+b+t0))+t2)))))
  (h8 : (3*(((((w+t0))+t2))+(((g+(a+b+t0)))))+t5+2*(((((d+t0))+t2))) < 2*(b+(b+(b+(b+(b+(a+b+t0))+t2)))) ∨ 3*((((((w+t0))+t2))+(((g+(a+b+t0)))))+t5) < 2*(b+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*((((((w+t0))+t2))+(((g+(a+b+t0)))))+t5)+2*(((((d+t0))+t2))) < 2*(b+(b+(b+(b+(b+(a+b+t0))+t2)))+((b+(b+(b+(a+b+t0))+t2))))))
  (h9 : ((b+(b+(b+(b+(a+b+t0))+t2)))+t5 < (((((w+t0))+t2))+(((g+(a+b+t0)))))+((b+(b+(b+(a+b+t0))+t2)))))
  (tree : Walk 5 .banBothL ⟨((b+(b+(b+(b+(a+b+t0))+t2)))), (b+(b+(b+(b+(b+(a+b+t0))+t2)))+t5), ((((((d+t0))+t2)))+t5), ((((((w+t0))+t2))+(((g+(a+b+t0)))))+t5), (((b+(b+(b+(a+b+t0))+t2)))+b+t5), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t6,c0,c1,_,_,c4,t⟩ |
    ⟨t6,f6,_,_,c2,_,_,_,t⟩ |
    ⟨t6,_,_,_,_,_,_,t⟩ |
    ⟨t6,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨(((b+(b+(b+(b+(a+b+t0))+t2))))), (((b+(b+(b+(b+(a+b+t0))+t2))))+(b+(b+(b+(b+(b+(a+b+t0))+t2)))+t5)), (((((((d+t0))+t2)))+t5)), (((((((w+t0))+t2))+(((g+(a+b+t0)))))+t5)), ((((b+(b+(b+(a+b+t0))+t2)))+b+t5)), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1354 a b d g t0 t2 t5 w h1 h3 h6 h2 h0 h9 h5 h8 h4 u4
  · have hh : Valid ⟨((b+(b+(b+(b+(b+(a+b+t0))+t2)))+t5)), (((b+(b+(b+(b+(a+b+t0))+t2))))+(b+(b+(b+(b+(b+(a+b+t0))+t2)))+t5)), (((((((d+t0))+t2)))+t5)), (((((((w+t0))+t2))+(((g+(a+b+t0)))))+t5)), ((((b+(b+(b+(a+b+t0))+t2)))+b+t5)+((b+(b+(b+(b+(a+b+t0))+t2))))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1356 a b d g t0 t2 t5 w h6 h0 h5 h2 h1 h8 h3 h9 u4 h4
  · exact d1358 a b g t0 t2 t5 w h1 h2 h5 c0 h4 h6 h0
  · exact d1360 a b d g t0 t2 t5 t6 w h2 c1 h1 h0 h4 c0 h6 h5 h7 c4
  · exact d1362 a b g t0 t2 t5 w h5 h2 c2 h6 h0 h1 h4
  · exact t
  · exact t
  · exact d1364 a b g t0 t2 t5 w h2 h6 h5 h1 c0 h0 h4
  · exact d1366 a b g t0 t2 t5 w c1 h7
  · exact d1368 a b g t0 t2 t5 w c1 h7


private theorem d1129 (a b d g t0 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (3*w+t0+2*d < 2*(a+b) ∨ 3*(w+t0) < 2*b ∨ 3*(w+t0)+2*d < 2*(a+b+g)))
  (h4 : (a+g < w))
  (h5 : ((b+(a+b+t0)) ≤ t2))
  (h6 : (3*((w+t0))+t2+2*((d+t0)) < 2*(b+(b+(a+b+t0))) ∨ 3*(((w+t0))+t2) < 2*(b+(a+b+t0)) ∨ 3*(((w+t0))+t2)+2*((d+t0)) < 2*(b+(b+(a+b+t0))+(g+(a+b+t0)))))
  (h7 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (h8 : (3*((((w+t0))+t2))+(((g+(a+b+t0))))+2*((((d+t0))+t2)) < 2*(b+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*((((w+t0))+t2))+(((g+(a+b+t0)))) < 2*(b+(b+(b+(a+b+t0))+t2))))
  (tree : Walk 6 .banBoth ⟨b, (b+(b+(b+(b+(a+b+t0))+t2))), (((((d+t0))+t2))), (((((w+t0))+t2))+(((g+(a+b+t0))))), ((b+(b+(b+(a+b+t0))+t2))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t5,c0,c1,_,_,_,t⟩ |
    ⟨t5,f5,_,_,c2,_,_,_,t⟩ |
    ⟨t5,_,c1,_,_,_,c5,t⟩ |
    ⟨t5,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,c3,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · exact d1130 a b d g t0 t2 w h0 h1 h2 h3 h4 h5 h6 h7 h8 v3 t
  · exact d1325 a b d g t0 t2 w h0 h1 h2 h4 h5 h7 v3 t
  · exact d1347 a b g t0 t2 w v3 c0
  · exact d1349 a b d g t0 t2 t5 w h0 h7 h2 h4 h1 c1 h5 c0
  · exact d1351 a b g t0 t2 w c2 v3
  · exact d1352 a b d g t0 t2 t5 w h0 h1 h2 h3 h4 h5 h7 v3 c1 c5 t
  · exact d1370 a b g t0 t2 w v3 c2
  · exact d1372 a b g t0 t2 w c0 v3
  · exact d1374 a b d g t0 t2 w h2 c3 h5 h0 h4 h1 c1
  · exact d1376 a b g t0 t2 w v3 c4


private theorem d1105 (a b d g t0 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (3*w+t0+2*d < 2*(a+b) ∨ 3*(w+t0) < 2*b ∨ 3*(w+t0)+2*d < 2*(a+b+g)))
  (h4 : (a+g < w))
  (h5 : ((b+(a+b+t0)) ≤ t2))
  (h6 : (3*((w+t0))+t2+2*((d+t0)) < 2*(b+(b+(a+b+t0))) ∨ 3*(((w+t0))+t2) < 2*(b+(a+b+t0)) ∨ 3*(((w+t0))+t2)+2*((d+t0)) < 2*(b+(b+(a+b+t0))+(g+(a+b+t0)))))
  (h7 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (tree : Walk 7 .banBoth ⟨b, (b+(b+(b+(a+b+t0))+t2)), ((((d+t0))+t2)), ((((w+t0))+t2)), (((g+(a+b+t0)))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t4,c0,c1,c2,_,_,t⟩ |
    ⟨t4,f4,c0,c1,_,_,_,_,t⟩ |
    ⟨t4,c0,c1,_,_,_,c5,t⟩ |
    ⟨t4,c0,c1,_,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,_,_,c3,t⟩ |
    ⟨c0,_,_,c3,_,t⟩
  · exact d1107 a b d g t0 t2 w h6 h5 h2 h0 c0 h4 h1
  · exact d1109 a b d g t0 t2 w h6 h4 h0 h1 h2 c0 h5
  · have hh : Valid ⟨((b+(b+(b+(a+b+t0))+t2))), (b+(b+(b+(b+(a+b+t0))+t2))), (((((d+t0))+t2))), (((((w+t0))+t2))), ((((g+(a+b+t0))))), .short⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1111 a b d g t0 t2 w h2 h7 h0 h3 h1 h4 u4 h6 h5
  · exact d1113 a b d g t0 t2 t4 w c1 h0 c2 h5 h1 h2 c0 h4
  · exact d1115 a b d g t0 t2 t4 w h4 c0 h5 h1 c1 h7 h0 h2
  · exact d1117 a b d g t0 t2 t4 w h0 c1 h2 h5 h1 h4 c0 c5
  · exact d1118 a b d g t0 t2 t4 w h0 h1 h2 h4 h5 h7 c0 c1 t
  · exact d1129 a b d g t0 t2 w h0 h1 h2 h3 h4 h5 h6 h7 c2 t
  · exact d1378 a b d g t0 t2 w h2 h5 h4 h0 h1 c3 c0
  · exact d1380 a b d g t0 t2 w c3 h1 h2 h0 h4 h5 c0


private theorem d1414 (a b d g t0 t2 t4 t6 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (a+g < w))
  (h4 : ((b+(a+b+t0)) ≤ t2))
  (h5 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (h6 : ((b+(b+(b+(a+b+t0))+t2)) ≤ t4))
  (h7 : (((((((w+t0))+t2))+t4)+((((g+(a+b+t0)))+b))) < ((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))))
  (h8 : (3*((((((w+t0))+t2))+t4)+((((g+(a+b+t0)))+b)))+t6+2*((((((d+t0))+t2))+t4)) < 2*(((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))) ∨ 3*(((((((w+t0))+t2))+t4)+((((g+(a+b+t0)))+b)))+t6) < 2*((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4)) ∨ 3*(((((((w+t0))+t2))+t4)+((((g+(a+b+t0)))+b)))+t6)+2*((((((d+t0))+t2))+t4)) < 2*(((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4)))))
  (h9 : (((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))+t6 < ((((((w+t0))+t2))+t4)+((((g+(a+b+t0)))+b)))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))))
  (tree : Walk 4 .banBothL ⟨(((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))), (((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))+t6), (((((((d+t0))+t2))+t4))+t6), (((((((w+t0))+t2))+t4)+((((g+(a+b+t0)))+b)))+t6), (((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))+((((b+(b+(a+b+t0))+t2))))+t6), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t7,c0,c1,_,_,c4,t⟩ |
    ⟨t7,f7,_,_,c2,_,_,_,t⟩ |
    ⟨t7,_,_,_,_,_,_,t⟩ |
    ⟨t7,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4)))), ((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4)))+(((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))+t6)), ((((((((d+t0))+t2))+t4))+t6)), ((((((((w+t0))+t2))+t4)+((((g+(a+b+t0)))+b)))+t6)), ((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))+((((b+(b+(a+b+t0))+t2))))+t6)), .long⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1416 a b d g t0 t2 t4 t6 w h3 h2 h0 h9 h1 h8 h5 h4 u4
  · have hh : Valid ⟨((((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))+t6)), ((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4)))+(((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))+t6)), ((((((((d+t0))+t2))+t4))+t6)), ((((((((w+t0))+t2))+t4)+((((g+(a+b+t0)))+b)))+t6)), ((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))+((((b+(b+(a+b+t0))+t2))))+t6)+(((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4)))), .long⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1418 a b d g t0 t2 t4 t6 w h9 h2 h5 h4 h0 h8 h1 h3 u4
  · exact d1420 a b g t0 t2 t4 t6 w h0 h1 c0 h5 h6 h2 h3 h4
  · exact d1422 a b d g t0 t2 t4 t6 t7 w c1 h5 h2 h0 h1 c0 h7 h9 h4 h3 c4
  · exact d1424 a b g t0 t2 t4 t6 w h3 h1 h2 h0 c2 h6 h5 h4
  · exact t
  · exact t
  · exact d1426 a b g t0 t2 t4 t6 w h1 h5 h4 h3 c0 h0 h2 h6
  · exact d1428 a b g t0 t2 t4 t6 w c1 h7
  · exact d1430 a b g t0 t2 t4 t6 w c1 h7


private theorem d1403 (a b d g t0 t2 t4 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (a+g < w))
  (h4 : ((b+(a+b+t0)) ≤ t2))
  (h5 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (h6 : ((b+(b+(b+(a+b+t0))+t2)) ≤ t4))
  (h7 : (3*((((w+t0))+t2))+t4+2*((((d+t0))+t2)) < 2*(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+t4) < 2*(b+(b+(b+(a+b+t0))+t2)) ∨ 3*(((((w+t0))+t2))+t4)+2*((((d+t0))+t2)) < 2*(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(((g+(a+b+t0)))+b))))
  (tree : Walk 5 .banBoth ⟨((((b+(b+(a+b+t0))+t2)))), ((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4)), ((((((d+t0))+t2))+t4)), ((((((w+t0))+t2))+t4)+((((g+(a+b+t0)))+b))), ((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4)), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t6,c0,c1,_,_,_,t⟩ |
    ⟨t6,f6,_,_,c2,_,_,_,t⟩ |
    ⟨t6,_,c1,_,_,_,c5,t⟩ |
    ⟨t6,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · have hh : Valid ⟨(((((b+(b+(a+b+t0))+t2))))), (((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))), (((((((d+t0))+t2))+t4))), (((((((w+t0))+t2))+t4)+((((g+(a+b+t0)))+b)))), (((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1405 a b d g t0 t2 t4 w h3 h0 h5 h1 h4 h2 h7 u4
  · have hh : Valid ⟨(((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))), (((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))), (((((((d+t0))+t2))+t4))), (((((((w+t0))+t2))+t4)+((((g+(a+b+t0)))+b)))), (((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))+((((b+(b+(a+b+t0))+t2))))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1407 a b d g t0 t2 t4 w h5 h4 u4 h1 h3 h2 h0 h7
  · exact d1409 a b g t0 t2 t4 w v3 c0
  · exact d1411 a b d g t0 t2 t4 t6 w h6 h3 c1 h2 c0 h1 h4 h0 h5
  · exact d1413 a b g t0 t2 t4 w v3 c2
  · exact d1414 a b d g t0 t2 t4 t6 w h0 h1 h2 h3 h4 h5 h6 v3 c1 c5 t
  · exact d1432 a b g t0 t2 t4 w c2 v3
  · exact d1434 a b g t0 t2 t4 w c0 v3
  · exact d1436 a b g t0 t2 t4 w h0 h1 h3 h2 h4 c1 h5
  · exact d1438 a b g t0 t2 t4 w v3 c4


private theorem d1388 (a b d g t0 t2 t4 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (a+g < w))
  (h4 : ((b+(a+b+t0)) ≤ t2))
  (h5 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (h6 : ((b+(b+(b+(a+b+t0))+t2)) ≤ t4))
  (h7 : (3*((((w+t0))+t2))+t4+2*((((d+t0))+t2)) < 2*(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+t4) < 2*(b+(b+(b+(a+b+t0))+t2)) ∨ 3*(((((w+t0))+t2))+t4)+2*((((d+t0))+t2)) < 2*(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(((g+(a+b+t0)))+b))))
  (tree : Walk 6 .banBoth ⟨(((b+(b+(a+b+t0))+t2))), (((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4), (((((d+t0))+t2))+t4), (((((w+t0))+t2))+t4), ((((g+(a+b+t0)))+b)), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t5,_,_,c2,_,_,t⟩ |
    ⟨t5,f5,c0,c1,_,_,_,_,t⟩ |
    ⟨t5,_,_,c2,_,_,_,t⟩ |
    ⟨t5,c0,c1,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d1390 a b g t0 t2 t4 w h0 c0 h5 h1 h4 h3 h2
  · exact d1392 a b g t0 t2 t4 w h4 h0 h1 h5 h3 h2 c0
  · have hh : Valid ⟨((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4)), ((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4)), ((((((d+t0))+t2))+t4)), ((((((w+t0))+t2))+t4)), (((((g+(a+b+t0)))+b))), .short⟩ := validOf (m := .banBoth) (n := 5) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1394 a b d g t0 t2 t4 w h3 h5 h1 u4 h7 h4 h0 h2
  · exact d1396 a b g t0 t2 t4 w h1 h5 h3 h4 h2 h0 c2
  · exact d1398 a b d g t0 t2 t4 t5 w h2 h4 h6 h0 h1 c1 h5 h3 c0
  · exact d1400 a b g t0 t2 t4 w h0 h5 h1 c2 h4 h3 h2
  · exact d1402 a b d g t0 t2 t4 t5 w h2 h1 c1 h4 h0 h5 h3 c0 h6
  · exact d1403 a b d g t0 t2 t4 w h0 h1 h2 h3 h4 h5 h6 h7 t
  · exact d1440 a b g t0 t2 t4 w h5 h4 h3 c0 h0 h1 h2
  · exact d1442 a b g t0 t2 t4 w h2 h1 h5 c0 h4 h0 h3


private theorem d1465 (a b d g t0 t2 t6 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : ((b+(a+b+t0)) ≤ t2))
  (h4 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (h5 : (3*((((w+t0))+t2))+((b+(b+(a+b+t0))+t2))+(((g+(a+b+t0)))+b)+2*((((d+t0))+t2)) < 2*(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+((b+(b+(a+b+t0))+t2)))+(((g+(a+b+t0)))+b) < 2*(b+(b+(b+(a+b+t0))+t2))))
  (h6 : ((((b+(b+(b+(a+b+t0))+t2)))) ≤ t6))
  (h7 : (3*((((((w+t0))+t2))+(((g+(a+b+t0)))+b)+((b+(b+(a+b+t0))+t2))))+t6+2*((((((d+t0))+t2))+((b+(b+(a+b+t0))+t2)))) < 2*((((b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+((b+(b+(a+b+t0))+t2))))) ∨ 3*(((((((w+t0))+t2))+(((g+(a+b+t0)))+b)+((b+(b+(a+b+t0))+t2))))+t6) < 2*(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+((b+(b+(a+b+t0))+t2)))) ∨ 3*(((((((w+t0))+t2))+(((g+(a+b+t0)))+b)+((b+(b+(a+b+t0))+t2))))+t6)+2*((((((d+t0))+t2))+((b+(b+(a+b+t0))+t2)))) < 2*((((b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))))))
  (tree : Walk 4 .banBothL ⟨((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+((b+(b+(a+b+t0))+t2))))), ((((b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+((b+(b+(a+b+t0))+t2))))+t6), (((((((d+t0))+t2))+((b+(b+(a+b+t0))+t2))))+t6), (((((((w+t0))+t2))+(((g+(a+b+t0)))+b)+((b+(b+(a+b+t0))+t2))))+t6), (((((b+(b+(a+b+t0))+t2))))), .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t7,c0,_,_,_,_,c5,t⟩ |
    ⟨t7,_,_,_,_,_,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · have hh : Valid ⟨(((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+((b+(b+(a+b+t0))+t2)))))), (((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+((b+(b+(a+b+t0))+t2)))))+((((b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+((b+(b+(a+b+t0))+t2))))+t6)), ((((((((d+t0))+t2))+((b+(b+(a+b+t0))+t2))))+t6)), ((((((((w+t0))+t2))+(((g+(a+b+t0)))+b)+((b+(b+(a+b+t0))+t2))))+t6)), ((((((b+(b+(a+b+t0))+t2)))))+((((b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+((b+(b+(a+b+t0))+t2))))+t6)), .long⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1467 a b d g t0 t2 t6 w h3 h4 h1 h5 h0 h7 h2 u4
  · have hh : Valid ⟨(((((b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+((b+(b+(a+b+t0))+t2))))+t6)), (((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+((b+(b+(a+b+t0))+t2)))))+((((b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+((b+(b+(a+b+t0))+t2))))+t6)), ((((((((d+t0))+t2))+((b+(b+(a+b+t0))+t2))))+t6)), ((((((((w+t0))+t2))+(((g+(a+b+t0)))+b)+((b+(b+(a+b+t0))+t2))))+t6)), ((((((b+(b+(a+b+t0))+t2)))))), .long⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1469 a b d g t0 t2 t6 w h7 h2 h5 h4 u4 h0 h1 h3
  · exact d1471 a b d g t0 t2 t6 t7 w c0 h0 h4 h5 h2 h3 h1 c5
  · exact t
  · exact d1473 a b d g t0 t2 t6 w h5 h1 h6 h0 h4 h2 h3 c3
  · exact d1475 a b d g t0 t2 t6 w c3 h3 h2 h4 h1 h5 h0 h6


private theorem d1487 (a b d g t0 t2 t7 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : ((b+(a+b+t0)) ≤ t2))
  (h4 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (h5 : (3*((((w+t0))+t2))+((b+(b+(a+b+t0))+t2))+(((g+(a+b+t0)))+b)+2*((((d+t0))+t2)) < 2*(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+((b+(b+(a+b+t0))+t2)))+(((g+(a+b+t0)))+b) < 2*(b+(b+(b+(a+b+t0))+t2))))
  (h6 : ((((((((w+t0))+t2))+(((g+(a+b+t0)))+b)+((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))))) < ((((b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+((b+(b+(a+b+t0))+t2)))))))
  (h7 : (((((b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+((b+(b+(a+b+t0))+t2)))))+t7 < (((((((w+t0))+t2))+(((g+(a+b+t0)))+b)+((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))))+((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+((b+(b+(a+b+t0))+t2)))))))
  (tree : Walk 3 .banBothL ⟨(((((b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+((b+(b+(a+b+t0))+t2)))))), (((((b+(b+(b+(a+b+t0))+t2)))))+((((b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+((b+(b+(a+b+t0))+t2)))))+t7), ((((((((d+t0))+t2))+((b+(b+(a+b+t0))+t2)))))+t7), ((((((((w+t0))+t2))+(((g+(a+b+t0)))+b)+((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))))+t7), (((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+((b+(b+(a+b+t0))+t2)))))+((((b+(b+(b+(a+b+t0))+t2)))))+t7), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t8,_,_,_,_,c4,t⟩ |
    ⟨t8,f8,_,_,c2,_,_,_,t⟩ |
    ⟨t8,_,_,_,_,_,_,t⟩ |
    ⟨t8,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d1489 a b d g t0 t2 t7 w h0 h7 h3 h2 h4 h1 h6 h5 c2
  · exact d1491 a b d g t0 t2 t7 w h0 h4 h2 h7 h1 h6 h3 h5 c2
  · exact d1493 a b d g t0 t2 t7 w h3 c0 h2 h1 h4 h5 h0
  · exact d1495 a b d g t0 t2 t7 w h7 h3 h2 h6 h1 h5 h4 h0 c4
  · exact d1497 a b d g t0 t2 t7 w h2 h1 h4 h0 h5 c2 h3
  · exact t
  · exact t
  · exact d1499 a b d g t0 t2 t7 w h2 h0 h1 c0 h5 h4 h3
  · exact d1501 a b g t0 t2 t7 w h6 c1
  · exact d1503 a b g t0 t2 t7 w h6 c1


private theorem d1476 (a b d g t0 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : ((b+(a+b+t0)) ≤ t2))
  (h4 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (h5 : (3*((((w+t0))+t2))+((b+(b+(a+b+t0))+t2))+(((g+(a+b+t0)))+b)+2*((((d+t0))+t2)) < 2*(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+((b+(b+(a+b+t0))+t2)))+(((g+(a+b+t0)))+b) < 2*(b+(b+(b+(a+b+t0))+t2))))
  (tree : Walk 4 .banBoth ⟨((((b+(b+(b+(a+b+t0))+t2))))), ((((b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+((b+(b+(a+b+t0))+t2))))), (((((((d+t0))+t2))+((b+(b+(a+b+t0))+t2))))), (((((((w+t0))+t2))+(((g+(a+b+t0)))+b)+((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))))), ((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+((b+(b+(a+b+t0))+t2))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t7,c0,c1,_,_,_,t⟩ |
    ⟨t7,f7,_,_,c2,_,_,_,t⟩ |
    ⟨t7,_,_,_,_,_,c5,t⟩ |
    ⟨t7,_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · have hh : Valid ⟨(((((b+(b+(b+(a+b+t0))+t2)))))), (((((b+(b+(b+(a+b+t0))+t2)))))+((((b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+((b+(b+(a+b+t0))+t2)))))), ((((((((d+t0))+t2))+((b+(b+(a+b+t0))+t2)))))), ((((((((w+t0))+t2))+(((g+(a+b+t0)))+b)+((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))))), (((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+((b+(b+(a+b+t0))+t2)))))), .long⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1478 a b d g t0 t2 w h4 h0 h5 h2 h1 h3 u4
  · have hh : Valid ⟨(((((b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+((b+(b+(a+b+t0))+t2)))))), (((((b+(b+(b+(a+b+t0))+t2)))))+((((b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+((b+(b+(a+b+t0))+t2)))))), ((((((((d+t0))+t2))+((b+(b+(a+b+t0))+t2)))))), ((((((((w+t0))+t2))+(((g+(a+b+t0)))+b)+((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))))), (((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+((b+(b+(a+b+t0))+t2)))))+((((b+(b+(b+(a+b+t0))+t2)))))), .long⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1480 a b d g t0 t2 w h5 h0 h4 u4 h2 h1 h3
  · exact d1482 a b g t0 t2 w c0 v3
  · exact d1484 a b d g t0 t2 t7 w h1 c0 h2 h0 c1 h5 h3 h4
  · exact d1486 a b g t0 t2 w v3 c2
  · exact d1487 a b d g t0 t2 t7 w h0 h1 h2 h3 h4 h5 v3 c5 t
  · exact d1505 a b g t0 t2 w c2 v3
  · exact d1507 a b d g t0 t2 w c2
  · exact d1509 a b d g t0 t2 w c3
  · exact d1511 a b d g t0 t2 w c3


private theorem d1452 (a b d g t0 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : ((b+(a+b+t0)) ≤ t2))
  (h4 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (h5 : (3*((((w+t0))+t2))+((b+(b+(a+b+t0))+t2))+(((g+(a+b+t0)))+b)+2*((((d+t0))+t2)) < 2*(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+((b+(b+(a+b+t0))+t2)))+(((g+(a+b+t0)))+b) < 2*(b+(b+(b+(a+b+t0))+t2))))
  (tree : Walk 5 .banBoth ⟨(((b+(b+(b+(a+b+t0))+t2)))), (((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+((b+(b+(a+b+t0))+t2)))), ((((((d+t0))+t2))+((b+(b+(a+b+t0))+t2)))), ((((((w+t0))+t2))+(((g+(a+b+t0)))+b)+((b+(b+(a+b+t0))+t2)))), ((((b+(b+(a+b+t0))+t2)))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t6,_,_,c2,_,_,t⟩ |
    ⟨t6,f6,c0,c1,_,_,_,_,t⟩ |
    ⟨t6,_,_,c2,_,_,_,t⟩ |
    ⟨t6,c0,c1,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d1454 a b d g t0 t2 w h1 h5 h3 h0 h2 c0 h4
  · exact d1456 a b d g t0 t2 w c0 h4 h3 h1 h2 h5 h0
  · have hh : Valid ⟨((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+((b+(b+(a+b+t0))+t2))))), ((((b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+((b+(b+(a+b+t0))+t2))))), (((((((d+t0))+t2))+((b+(b+(a+b+t0))+t2))))), (((((((w+t0))+t2))+(((g+(a+b+t0)))+b)+((b+(b+(a+b+t0))+t2))))), (((((b+(b+(a+b+t0))+t2))))), .short⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1458 a b d g t0 t2 w h0 h1 h4 u4 h3 h5 h2
  · exact d1460 a b d g t0 t2 w h2 h1 h4 h0 c2 h3 h5
  · exact d1462 a b d g t0 t2 t6 w h5 h0 c1 h2 h3 c0 h4 h1
  · exact d1464 a b d g t0 t2 w h1 h4 h5 h0 c2 h2 h3
  · exact d1465 a b d g t0 t2 t6 w h0 h1 h2 h3 h4 h5 c0 c1 t
  · exact d1476 a b d g t0 t2 w h0 h1 h2 h3 h4 h5 t
  · exact d1513 a b d g t0 t2 w c0 h3 h0 h1 h5 h4 h2
  · exact d1515 a b d g t0 t2 w h5 h2 h4 h1 h3 c0 h0


private theorem d1451 (a b d g t0 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : ((b+(a+b+t0)) ≤ t2))
  (h4 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (h5 : (3*((((w+t0))+t2))+((b+(b+(a+b+t0))+t2))+(((g+(a+b+t0)))+b)+2*((((d+t0))+t2)) < 2*(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+((b+(b+(a+b+t0))+t2)))+(((g+(a+b+t0)))+b) < 2*(b+(b+(b+(a+b+t0))+t2))))
  (tree : Walk 6 .banBothV ⟨((b+(b+(b+(a+b+t0))+t2))), (((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+((b+(b+(a+b+t0))+t2))), (((((d+t0))+t2))+((b+(b+(a+b+t0))+t2))), (((((w+t0))+t2))+(((g+(a+b+t0)))+b)+((b+(b+(a+b+t0))+t2))), (((b+(b+(a+b+t0))+t2))), .forced⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t5,c0,c1,_,_,_,t⟩ |
    ⟨t5,c0,_,_,_,_,c5,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · exact d1452 a b d g t0 t2 w h0 h1 h2 h3 h4 h5 t
  · exact t
  · exact d1517 a b d g t0 t2 t5 w h1 h2 c0 h0 h5 c1 h3 h4
  · exact d1519 a b d g t0 t2 t5 w h2 h4 c0 h1 c5 h3 h5 h0
  · exact d1521 a b d g t0 t2 w c3
  · exact d1523 a b d g t0 t2 w c3


private theorem d1381 (a b d g t0 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (a+g < w))
  (h4 : ((b+(a+b+t0)) ≤ t2))
  (h5 : ((b+(b+(a+b+t0))+t2) < (((w+t0))+t2)+((g+(a+b+t0)))))
  (tree : Walk 7 .banBoth ⟨((b+(b+(a+b+t0))+t2)), (b+(b+(b+(a+b+t0))+t2)), ((((d+t0))+t2)), ((((w+t0))+t2)), (((g+(a+b+t0)))+b), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t4,c0,c1,_,_,_,t⟩ |
    ⟨t4,f4,_,_,c2,_,_,_,t⟩ |
    ⟨t4,c0,_,_,_,_,c5,t⟩ |
    ⟨t4,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,c4,t⟩
  · have hh : Valid ⟨(((b+(b+(a+b+t0))+t2))), (((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))), (((((d+t0))+t2))), (((((w+t0))+t2))), ((((g+(a+b+t0)))+b)), .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1383 a b g t0 t2 w h1 h0 u4 h2 h3
  · have hh : Valid ⟨((b+(b+(b+(a+b+t0))+t2))), (((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))), (((((d+t0))+t2))), (((((w+t0))+t2))), ((((g+(a+b+t0)))+b)+((b+(b+(a+b+t0))+t2))), .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1385 a b g t0 t2 w h1 h0 h2 u4 h3
  · exact d1387 a b g t0 t2 w h3 h0 c0 h1 h2 h5
  · exact d1388 a b d g t0 t2 t4 w h0 h1 h2 h3 h4 h5 c0 c1 t
  · exact d1444 a b g t0 t2 w h2 h0 h5 c2 h3 h1
  · exact d1446 a b g t0 t2 t4 w h5 h2 h4 c5 h1 h3 h0 c0
  · exact d1448 a b g t0 t2 w c2 h5 h3 h0 h1 h2
  · exact d1450 a b g t0 t2 w h5 h0 c0 h1 h2 h3
  · exact d1451 a b d g t0 t2 w h0 h1 h3 h4 h5 c3 t
  · exact d1525 a b d g t0 t2 w c3 c4 h4 h3 h5 h1 h0


private theorem d1555 (a b d g t0 t2 t4 t6 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (a+g < w))
  (h4 : ((b+(a+b+t0)) ≤ t2))
  (h5 : (((b+(b+(a+b+t0))+t2)) < ((((w+t0))+t2))+(((g+(a+b+t0))))))
  (h6 : (((((((w+t0))+t2))+t4)+((((g+(a+b+t0)))))) < (((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))))
  (h7 : ((((b+(b+(b+(a+b+t0))+t2)))) ≤ t6))
  (h8 : (3*((((((w+t0))+t2))+t4)+((((g+(a+b+t0))))))+t6+2*((((((d+t0))+t2))+t4)) < 2*((((b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))) ∨ 3*(((((((w+t0))+t2))+t4)+((((g+(a+b+t0))))))+t6) < 2*(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4)) ∨ 3*(((((((w+t0))+t2))+t4)+((((g+(a+b+t0))))))+t6)+2*((((((d+t0))+t2))+t4)) < 2*((((b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4)))))
  (h9 : ((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))+t6 < ((((((w+t0))+t2))+t4)+((((g+(a+b+t0))))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))))
  (tree : Walk 4 .banBothL ⟨((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))), ((((b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))+t6), (((((((d+t0))+t2))+t4))+t6), (((((((w+t0))+t2))+t4)+((((g+(a+b+t0))))))+t6), (((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))+(((b+(b+(b+(a+b+t0))+t2))))+t6), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t7,c0,c1,_,_,c4,t⟩ |
    ⟨t7,f7,_,_,c2,_,_,_,t⟩ |
    ⟨t7,_,_,_,_,_,_,t⟩ |
    ⟨t7,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨(((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4)))), (((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4)))+((((b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))+t6)), ((((((((d+t0))+t2))+t4))+t6)), ((((((((w+t0))+t2))+t4)+((((g+(a+b+t0))))))+t6)), ((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))+(((b+(b+(b+(a+b+t0))+t2))))+t6)), .long⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1557 a b d g t0 t2 t4 t6 w h5 h2 h3 h0 h4 h8 h1 h9 u4
  · have hh : Valid ⟨(((((b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))+t6)), (((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4)))+((((b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))+t6)), ((((((((d+t0))+t2))+t4))+t6)), ((((((((w+t0))+t2))+t4)+((((g+(a+b+t0))))))+t6)), ((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))+(((b+(b+(b+(a+b+t0))+t2))))+t6)+((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4)))), .long⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1559 a b d g t0 t2 t4 t6 w h5 h3 h8 h9 h1 h0 h2 u4 h4
  · exact d1561 a b g t0 t2 t4 t6 w h0 h1 h7 c0 h3 h4 h5 h2 h9
  · exact d1563 a b d g t0 t2 t4 t6 t7 w h6 h1 h0 h4 h9 h5 h3 h2 c0 c1 c4
  · exact d1565 a b g t0 t2 t4 t6 w h3 h0 h4 h9 h1 h5 c2 h7 h2
  · exact t
  · exact t
  · exact d1567 a b g t0 t2 t4 t6 w h5 h1 h7 c0 h2 h3 h9 h4 h0
  · exact d1569 a b g t0 t2 t4 t6 w c1 h6
  · exact d1571 a b g t0 t2 t4 t6 w c1 h6


private theorem d1544 (a b d g t0 t2 t4 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (a+g < w))
  (h4 : ((b+(a+b+t0)) ≤ t2))
  (h5 : (((b+(b+(a+b+t0))+t2)) < ((((w+t0))+t2))+(((g+(a+b+t0))))))
  (h6 : (3*(((((w+t0))+t2))+t4)+((((g+(a+b+t0)))))+2*(((((d+t0))+t2))+t4) < 2*(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4)) ∨ 3*(((((w+t0))+t2))+t4)+((((g+(a+b+t0))))) < 2*(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4)))
  (tree : Walk 5 .banBoth ⟨(((b+(b+(b+(a+b+t0))+t2)))), (((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4)), ((((((d+t0))+t2))+t4)), ((((((w+t0))+t2))+t4)+((((g+(a+b+t0)))))), ((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4)), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,v4,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t6,c0,c1,_,_,_,t⟩ |
    ⟨t6,f6,_,_,c2,_,_,_,t⟩ |
    ⟨t6,c0,c1,_,_,_,c5,t⟩ |
    ⟨t6,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · have hh : Valid ⟨((((b+(b+(b+(a+b+t0))+t2))))), ((((b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))), (((((((d+t0))+t2))+t4))), (((((((w+t0))+t2))+t4)+((((g+(a+b+t0))))))), (((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1546 a b d g t0 t2 t4 w h3 h4 h1 u4 h0 h5 h2 h6
  · have hh : Valid ⟨((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))), ((((b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))), (((((((d+t0))+t2))+t4))), (((((((w+t0))+t2))+t4)+((((g+(a+b+t0))))))), (((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4))+(((b+(b+(b+(a+b+t0))+t2))))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1548 a b d g t0 t2 t4 w u4 h4 h6 h3 h5 h2 h0 h1
  · exact d1550 a b g t0 t2 t4 w v3 c0
  · exact d1552 a b d g t0 t2 t4 t6 w h5 h2 c1 h3 h0 c0 h1 h4 v4
  · exact d1554 a b g t0 t2 t4 w c2 v3
  · exact d1555 a b d g t0 t2 t4 t6 w h0 h1 h2 h3 h4 h5 v3 c0 c1 c5 t
  · exact d1573 a b g t0 t2 t4 w c2 v3
  · exact d1575 a b g t0 t2 t4 w v3 c0
  · exact d1577 a b g t0 t2 t4 w h2 h4 h3 h5 h0 h1 c1
  · exact d1579 a b g t0 t2 t4 w v3 c4


private theorem d1533 (a b d g t0 t2 t4 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (a+g < w))
  (h4 : ((b+(a+b+t0)) ≤ t2))
  (h5 : (((b+(b+(a+b+t0))+t2)) ≤ t4))
  (h6 : (3*((((w+t0))+t2))+t4+2*((((d+t0))+t2)) < 2*(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+t4) < 2*(b+(b+(b+(a+b+t0))+t2)) ∨ 3*(((((w+t0))+t2))+t4)+2*((((d+t0))+t2)) < 2*(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(((g+(a+b+t0)))))))
  (h7 : (((b+(b+(a+b+t0))+t2)) < ((((w+t0))+t2))+(((g+(a+b+t0))))))
  (tree : Walk 6 .banBothL ⟨((b+(b+(b+(a+b+t0))+t2))), (((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4), (((((d+t0))+t2))+t4), (((((w+t0))+t2))+t4), ((((g+(a+b+t0))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t5,_,_,c2,_,_,t⟩ |
    ⟨t5,f5,c0,c1,_,_,_,_,t⟩ |
    ⟨t5,_,_,_,_,_,_,t⟩ |
    ⟨t5,_,_,_,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d1535 a b g t0 t2 t4 w h0 c0 h3 h7 h1 h4 h2
  · exact d1537 a b g t0 t2 t4 w c0 h1 h4 h3 h7 h2 h0
  · have hh : Valid ⟨((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4)), (((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+t4)), ((((((d+t0))+t2))+t4)), ((((((w+t0))+t2))+t4)), (((((g+(a+b+t0)))))), .short⟩ := validOf (m := .banBoth) (n := 5) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1539 a b d g t0 t2 t4 w h2 h1 u4 h6 h7 h4 h3 h0
  · exact d1541 a b g t0 t2 t4 w c2 h1 h4 h3 h0 h2 h7
  · exact d1543 a b d g t0 t2 t4 t5 w h3 h7 h4 h2 h0 h5 h1 c1 c0
  · exact t
  · exact t
  · exact d1544 a b d g t0 t2 t4 w h0 h1 h2 h3 h4 h7 c2 t
  · exact d1581 a b g t0 t2 t4 w h3 h2 h0 h1 c0 h4 h7
  · exact d1583 a b g t0 t2 t4 w h4 h3 c0 h2 h1 h0 h7


private theorem d1598 (a b d g t0 t2 t6 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : ((b+(a+b+t0)) ≤ t2))
  (h4 : (((b+(b+(a+b+t0))+t2)) < ((((w+t0))+t2))+(((g+(a+b+t0))))))
  (h5 : (3*((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(((g+(a+b+t0))))+2*((((d+t0))+t2)) < 2*(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))+(((g+(a+b+t0)))) < 2*(b+(b+(b+(a+b+t0))+t2))))
  (h6 : (((((b+(b+(a+b+t0))+t2)))) ≤ t6))
  (h7 : (3*((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+t6+2*((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))) < 2*(((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))) ∨ 3*(((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+t6) < 2*((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))) ∨ 3*(((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+t6)+2*((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))) < 2*(((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))))))
  (tree : Walk 4 .banBothL ⟨(((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))), (((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6), (((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6), (((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+t6), ((((b+(b+(b+(a+b+t0))+t2))))), .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t7,c0,_,_,_,_,c5,t⟩ |
    ⟨t7,_,_,_,_,_,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · have hh : Valid ⟨((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))), ((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6)), ((((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6)), ((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+t6)), (((((b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6)), .long⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1600 a b d g t0 t2 t6 w h0 h3 h5 h7 h2 h4 h1 u4
  · have hh : Valid ⟨((((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6)), ((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6)), ((((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6)), ((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+t6)), (((((b+(b+(b+(a+b+t0))+t2)))))), .long⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1602 a b d g t0 t2 t6 w h7 h0 h2 h5 h1 h4 u4 h3
  · exact d1604 a b d g t0 t2 t6 t7 w h3 h1 c0 h5 h0 h2 h4 c5
  · exact t
  · exact d1606 a b d g t0 t2 t6 w h1 h5 h4 h3 h6 c3 h2 h0
  · exact d1608 a b d g t0 t2 t6 w h5 h2 h3 h1 h4 h0 h6 c3


private theorem d1621 (a b d g t0 t2 t8 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : ((b+(a+b+t0)) ≤ t2))
  (h4 : (((b+(b+(a+b+t0))+t2)) < ((((w+t0))+t2))+(((g+(a+b+t0))))))
  (h5 : (3*((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(((g+(a+b+t0))))+2*((((d+t0))+t2)) < 2*(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))+(((g+(a+b+t0)))) < 2*(b+(b+(b+(a+b+t0))+t2))))
  (h6 : ((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2))))) < (((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))
  (h7 : (((((((b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+t8 < ((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))))
  (tree : Walk 2 .banBothL ⟨(((((((b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))), (((((((b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+t8), (((((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+t8), (((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2))))))+t8), (((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2))))))+t8), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t9,_,_,_,_,c4,t⟩ |
    ⟨t9,f9,_,_,c2,_,_,_,t⟩ |
    ⟨t9,_,_,_,_,_,_,t⟩ |
    ⟨t9,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d1623 a b d g t0 t2 t8 w h2 h7 h1 h5 h3 h0 h4 h6 c2
  · exact d1625 a b d g t0 t2 t8 w h7 h1 h3 h4 h2 c2 h0 h5 h6
  · exact d1627 a b d g t0 t2 t8 w h4 c0 h0 h5 h2 h1 h3
  · exact d1629 a b d g t0 t2 t8 w h0 h5 h3 h7 h4 h6 h1 h2 c4
  · exact d1631 a b d g t0 t2 t8 w h2 c2 h5 h0 h1 h3 h4
  · exact t
  · exact t
  · exact d1633 a b d g t0 t2 t8 w h0 h2 h1 h3 h4 h5 c0
  · exact d1635 a b g t0 t2 t8 w h6 c1
  · exact d1637 a b g t0 t2 t8 w c1 h6


private theorem d1610 (a b d g t0 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : ((b+(a+b+t0)) ≤ t2))
  (h4 : (((b+(b+(a+b+t0))+t2)) < ((((w+t0))+t2))+(((g+(a+b+t0))))))
  (h5 : (3*((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(((g+(a+b+t0))))+2*((((d+t0))+t2)) < 2*(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))+(((g+(a+b+t0)))) < 2*(b+(b+(b+(a+b+t0))+t2))))
  (h6 : ((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2))))) < (((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))
  (tree : Walk 3 .banBoth ⟨((((((b+(b+(a+b+t0))+t2)))))), ((((((b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))), ((((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))), ((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))))), ((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t8,c0,c1,_,_,_,t⟩ |
    ⟨t8,f8,_,_,c2,_,_,_,t⟩ |
    ⟨t8,_,_,_,_,_,c5,t⟩ |
    ⟨t8,_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · have hh : Valid ⟨(((((((b+(b+(a+b+t0))+t2))))))), (((((((b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))), (((((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))), (((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2))))))), (((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))), .long⟩ := validOf (m := .banBoth) (n := 2) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1612 a b d g t0 t2 w h5 h2 h1 h3 h4 u4 h0
  · have hh : Valid ⟨(((((((b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))), (((((((b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))), (((((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))), (((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2))))))), (((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2))))))), .long⟩ := validOf (m := .banBoth) (n := 2) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1614 a b d g t0 t2 w h2 h1 u4 h4 h3 h0 h5
  · exact d1616 a b g t0 t2 w c0 h6
  · exact d1618 a b d g t0 t2 t8 w c1 h5 h4 h2 h3 h0 h1 c0
  · exact d1620 a b g t0 t2 w h6 c2
  · exact d1621 a b d g t0 t2 t8 w h0 h1 h2 h3 h4 h5 h6 c5 t
  · exact d1639 a b g t0 t2 w h6 c2
  · exact d1641 a b d g t0 t2 w c2
  · exact d1643 a b d g t0 t2 w c3
  · exact d1645 a b d g t0 t2 w c3


private theorem d1646 (a b d g t0 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : ((b+(a+b+t0)) ≤ t2))
  (h4 : (((b+(b+(a+b+t0))+t2)) < ((((w+t0))+t2))+(((g+(a+b+t0))))))
  (h5 : (3*((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(((g+(a+b+t0))))+2*((((d+t0))+t2)) < 2*(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))+(((g+(a+b+t0)))) < 2*(b+(b+(b+(a+b+t0))+t2))))
  (h6 : ((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2))))) < (((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))
  (tree : Walk 3 .banBoth ⟨((((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))), ((((((b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))), ((((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))), ((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))))), ((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2)))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t8,_,_,_,_,c4,t⟩ |
    ⟨t8,f8,_,_,c2,_,_,_,t⟩ |
    ⟨t8,_,_,_,_,c4,_,t⟩ |
    ⟨t8,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d1648 a b g t0 t2 w v3 c2 h6
  · exact d1650 a b g t0 t2 w h6 c2 v3
  · exact d1652 a b d g t0 t2 w h0 h2 h5 h3 h4 c0 h1
  · exact d1654 a b g t0 t2 w v3 c4 h6
  · exact d1656 a b d g t0 t2 w h4 h5 c2 h1 h2 h3 h0
  · exact d1658 a b g t0 t2 w v3 h6 c4
  · exact d1660 a b d g t0 t2 w h2 h1 h3 h5 c2 h4 h0
  · exact d1662 a b d g t0 t2 w h0 h1 h5 h4 c0 h2 h3
  · exact d1664 a b g t0 t2 w h6 c1
  · exact d1666 a b g t0 t2 w h6 c1


private theorem d1673 (a b d g t0 t2 t7 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : ((b+(a+b+t0)) ≤ t2))
  (h4 : (((b+(b+(a+b+t0))+t2)) < ((((w+t0))+t2))+(((g+(a+b+t0))))))
  (h5 : (3*((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(((g+(a+b+t0))))+2*((((d+t0))+t2)) < 2*(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))+(((g+(a+b+t0)))) < 2*(b+(b+(b+(a+b+t0))+t2))))
  (h6 : ((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2))))) < (((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))
  (h7 : ((((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+t7 < (((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))
  (tree : Walk 3 .banBothL ⟨((((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))), ((((((b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+t7), ((((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+t7), ((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))))+t7), ((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2)))))+t7), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t8,_,_,_,_,c4,t⟩ |
    ⟨t8,f8,_,_,c2,_,_,_,t⟩ |
    ⟨t8,_,_,_,_,_,_,t⟩ |
    ⟨t8,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d1675 a b d g t0 t2 t7 w h0 h7 h3 h1 c2 h2 h6 h4 h5
  · exact d1677 a b d g t0 t2 t7 w c2 h5 h7 h6 h0 h4 h3 h1 h2
  · exact d1679 a b d g t0 t2 t7 w h1 h3 h5 c0 h2 h0 h4
  · exact d1681 a b d g t0 t2 t7 w h2 h7 h6 h1 h4 h3 h5 h0 c4
  · exact d1683 a b d g t0 t2 t7 w h4 h1 h3 h0 c2 h5 h2
  · exact t
  · exact t
  · exact d1685 a b d g t0 t2 t7 w h4 c0 h1 h0 h2 h5 h3
  · exact d1687 a b g t0 t2 t7 w h6 c1
  · exact d1689 a b g t0 t2 t7 w c1 h6


private theorem d1609 (a b d g t0 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : ((b+(a+b+t0)) ≤ t2))
  (h4 : (((b+(b+(a+b+t0))+t2)) < ((((w+t0))+t2))+(((g+(a+b+t0))))))
  (h5 : (3*((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(((g+(a+b+t0))))+2*((((d+t0))+t2)) < 2*(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))+(((g+(a+b+t0)))) < 2*(b+(b+(b+(a+b+t0))+t2))))
  (tree : Walk 4 .banBoth ⟨(((((b+(b+(a+b+t0))+t2))))), (((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))), (((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))), (((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2))))), (((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t7,c0,c1,_,_,_,t⟩ |
    ⟨t7,f7,_,_,c2,_,_,_,t⟩ |
    ⟨t7,_,_,_,_,_,c5,t⟩ |
    ⟨t7,_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · exact d1610 a b d g t0 t2 w h0 h1 h2 h3 h4 h5 v3 t
  · exact d1646 a b d g t0 t2 w h0 h1 h2 h3 h4 h5 v3 t
  · exact d1668 a b g t0 t2 w v3 c0
  · exact d1670 a b d g t0 t2 t7 w h5 h0 h4 h1 c0 c1 h3 h2
  · exact d1672 a b g t0 t2 w v3 c2
  · exact d1673 a b d g t0 t2 t7 w h0 h1 h2 h3 h4 h5 v3 c5 t
  · exact d1691 a b g t0 t2 w c2 v3
  · exact d1693 a b d g t0 t2 w c2
  · exact d1695 a b d g t0 t2 w c3
  · exact d1697 a b d g t0 t2 w c3


private theorem d1585 (a b d g t0 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : ((b+(a+b+t0)) ≤ t2))
  (h4 : (((b+(b+(a+b+t0))+t2)) < ((((w+t0))+t2))+(((g+(a+b+t0))))))
  (h5 : (3*((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(((g+(a+b+t0))))+2*((((d+t0))+t2)) < 2*(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))+(((g+(a+b+t0)))) < 2*(b+(b+(b+(a+b+t0))+t2))))
  (tree : Walk 5 .banBoth ⟨((((b+(b+(a+b+t0))+t2)))), ((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))), ((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))), ((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2)))), (((b+(b+(b+(a+b+t0))+t2)))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t6,_,_,c2,_,_,t⟩ |
    ⟨t6,f6,c0,c1,_,_,_,_,t⟩ |
    ⟨t6,_,_,c2,_,_,_,t⟩ |
    ⟨t6,c0,c1,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d1587 a b d g t0 t2 w h2 h3 h5 h0 h1 c0 h4
  · exact d1589 a b d g t0 t2 w c0 h1 h2 h0 h5 h4 h3
  · have hh : Valid ⟨(((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))), (((((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))), (((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))), (((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))), ((((b+(b+(b+(a+b+t0))+t2))))), .short⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1591 a b d g t0 t2 w h4 h2 h1 u4 h0 h3 h5
  · exact d1593 a b d g t0 t2 w h1 c2 h2 h5 h0 h4 h3
  · exact d1595 a b d g t0 t2 t6 w c1 h5 h2 h3 h4 h1 c0 h0
  · exact d1597 a b d g t0 t2 w h1 h5 h0 h2 h3 h4 c2
  · exact d1598 a b d g t0 t2 t6 w h0 h1 h2 h3 h4 h5 c0 c1 t
  · exact d1609 a b d g t0 t2 w h0 h1 h2 h3 h4 h5 t
  · exact d1699 a b d g t0 t2 w h1 h0 c0 h5 h2 h4 h3
  · exact d1701 a b d g t0 t2 w h2 h3 h1 c0 h0 h5 h4


private theorem d1735 (a b d g t0 t2 t6 t8 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : ((b+(a+b+t0)) ≤ t2))
  (h4 : (((b+(b+(a+b+t0))+t2)) < ((((w+t0))+t2))+(((g+(a+b+t0))))))
  (h5 : (3*((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(((g+(a+b+t0))))+2*((((d+t0))+t2)) < 2*(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))+(((g+(a+b+t0)))) < 2*(b+(b+(b+(a+b+t0))+t2))))
  (h6 : (((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))) ≤ t6))
  (h7 : (((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+t6)+((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2)))))) < ((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6))))
  (h8 : (3*((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+t6)+((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))))))+t8+2*((((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6)) < 2*(((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6))) ∨ 3*(((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+t6)+((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))))))+t8) < 2*((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6)) ∨ 3*(((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+t6)+((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))))))+t8)+2*((((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6)) < 2*(((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6))+((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6)))))
  (h9 : (((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6))+t8 < ((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+t6)+((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6))))
  (tree : Walk 2 .banBothL ⟨(((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6))), (((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6))+t8), (((((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6))+t8), (((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+t6)+((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))))))+t8), (((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6))+((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+t8), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t9,c0,c1,_,_,c4,t⟩ |
    ⟨t9,f9,_,_,c2,_,_,_,t⟩ |
    ⟨t9,_,_,_,_,_,_,t⟩ |
    ⟨t9,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨((((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6)))), ((((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6)))+(((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6))+t8)), ((((((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6))+t8)), ((((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+t6)+((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))))))+t8)), ((((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6))+((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+t8)), .long⟩ := validOf (m := .banBoth) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1737 a b d g t0 t2 t6 t8 w h0 h2 h4 h1 h5 h8 h3 h9 u4
  · have hh : Valid ⟨((((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6))+t8)), ((((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6)))+(((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6))+t8)), ((((((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6))+t8)), ((((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+t6)+((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))))))+t8)), ((((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6))+((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+t8)+(((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6)))), .long⟩ := validOf (m := .banBoth) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1739 a b d g t0 t2 t6 t8 w h5 h4 h2 h8 u4 h9 h3 h1 h0
  · exact d1741 a b d g t0 t2 t6 t8 w h0 h6 h1 h4 c0 h2 h5 h3
  · exact d1743 a b d g t0 t2 t6 t8 t9 w h3 h1 c0 h4 h5 c1 h9 h2 h7 h0 c4
  · exact d1745 a b d g t0 t2 t6 t8 w h6 h5 h1 h2 h0 h4 c2 h3
  · exact t
  · exact t
  · exact d1747 a b d g t0 t2 t6 t8 w h5 h2 h1 h0 h6 c0 h4 h3
  · exact d1749 a b g t0 t2 t6 t8 w h7 c1
  · exact d1751 a b g t0 t2 t6 t8 w c1 h7


private theorem d1724 (a b d g t0 t2 t6 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : ((b+(a+b+t0)) ≤ t2))
  (h4 : (((b+(b+(a+b+t0))+t2)) < ((((w+t0))+t2))+(((g+(a+b+t0))))))
  (h5 : (3*((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(((g+(a+b+t0))))+2*((((d+t0))+t2)) < 2*(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))+(((g+(a+b+t0)))) < 2*(b+(b+(b+(a+b+t0))+t2))))
  (h6 : (((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))) ≤ t6))
  (h7 : (3*((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+t6+2*((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))) < 2*(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))) ∨ 3*(((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+t6) < 2*((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))) ∨ 3*(((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+t6)+2*((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))) < 2*(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2)))))))
  (tree : Walk 3 .banBoth ⟨((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))), ((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6)), ((((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6)), ((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+t6)+((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2)))))), ((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6)), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t8,c0,c1,_,_,_,t⟩ |
    ⟨t8,f8,_,_,c2,_,_,_,t⟩ |
    ⟨t8,_,c1,_,_,_,c5,t⟩ |
    ⟨t8,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · have hh : Valid ⟨(((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))), (((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6))), (((((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6))), (((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+t6)+((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))))))), (((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6))), .long⟩ := validOf (m := .banBoth) (n := 2) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1726 a b d g t0 t2 t6 w h3 h4 h0 h5 h2 h7 h1 u4
  · have hh : Valid ⟨(((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6))), (((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6))), (((((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6))), (((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+t6)+((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))))))), (((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6))+((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))), .long⟩ := validOf (m := .banBoth) (n := 2) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1728 a b d g t0 t2 t6 w u4 h5 h2 h1 h7 h0 h4 h3
  · exact d1730 a b g t0 t2 t6 w c0 v3
  · exact d1732 a b d g t0 t2 t6 t8 w h5 h4 c0 h3 h2 h6 c1 h1 h0
  · exact d1734 a b g t0 t2 t6 w v3 c2
  · exact d1735 a b d g t0 t2 t6 t8 w h0 h1 h2 h3 h4 h5 h6 v3 c1 c5 t
  · exact d1753 a b g t0 t2 t6 w c2 v3
  · exact d1755 a b g t0 t2 t6 w c0 v3
  · exact d1757 a b d g t0 t2 t6 w h1 h2 h3 c1 h0 h5 h4
  · exact d1759 a b g t0 t2 t6 w c4 v3


private theorem d1709 (a b d g t0 t2 t6 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : ((b+(a+b+t0)) ≤ t2))
  (h4 : (((b+(b+(a+b+t0))+t2)) < ((((w+t0))+t2))+(((g+(a+b+t0))))))
  (h5 : (3*((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(((g+(a+b+t0))))+2*((((d+t0))+t2)) < 2*(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))+(((g+(a+b+t0)))) < 2*(b+(b+(b+(a+b+t0))+t2))))
  (h6 : (((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))) ≤ t6))
  (h7 : (3*((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+t6+2*((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))) < 2*(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))) ∨ 3*(((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+t6) < 2*((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))) ∨ 3*(((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+t6)+2*((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))) < 2*(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2)))))))
  (tree : Walk 4 .banBoth ⟨(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))), (((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6), (((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6), (((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+t6), ((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t7,_,_,c2,_,_,t⟩ |
    ⟨t7,f7,c0,c1,_,_,_,_,t⟩ |
    ⟨t7,_,_,c2,_,_,_,t⟩ |
    ⟨t7,c0,c1,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d1711 a b d g t0 t2 t6 w h5 h3 h4 h1 h2 h0 c0
  · exact d1713 a b d g t0 t2 t6 w h5 h3 h0 h2 h1 c0 h4
  · have hh : Valid ⟨((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6)), ((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6)), ((((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+t6)), ((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+t6)), (((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2)))))), .short⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1715 a b d g t0 t2 t6 w h1 h5 h4 h7 u4 h2 h3 h0
  · exact d1717 a b d g t0 t2 t6 w h0 c2 h2 h3 h5 h1 h4
  · exact d1719 a b d g t0 t2 t6 t7 w h6 c1 h1 h2 h3 c0 h5 h0 h4
  · exact d1721 a b d g t0 t2 t6 w h0 h3 h5 h2 c2 h1 h4
  · exact d1723 a b d g t0 t2 t6 t7 w h5 h1 c0 h0 h2 h4 h3 h6 c1
  · exact d1724 a b d g t0 t2 t6 w h0 h1 h2 h3 h4 h5 h6 h7 t
  · exact d1761 a b d g t0 t2 t6 w h1 h4 h3 h0 h2 h5 c0
  · exact d1763 a b d g t0 t2 t6 w h4 h0 h2 h1 h5 h3 c0


private theorem d1786 (a b d g t0 t2 t8 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : ((b+(a+b+t0)) ≤ t2))
  (h4 : (((b+(b+(a+b+t0))+t2)) < ((((w+t0))+t2))+(((g+(a+b+t0))))))
  (h5 : (3*((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(((g+(a+b+t0))))+2*((((d+t0))+t2)) < 2*(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))+(((g+(a+b+t0)))) < 2*(b+(b+(b+(a+b+t0))+t2))))
  (h6 : (((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))) ≤ t8))
  (h7 : (3*((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+t8+2*((((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))) < 2*(((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))) ∨ 3*(((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+t8) < 2*((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))) ∨ 3*(((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+t8)+2*((((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))) < 2*(((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))))
  (tree : Walk 2 .banBothL ⟨(((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))), (((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+t8), (((((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+t8), (((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+t8), (((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))), .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t9,c0,_,_,_,_,c5,t⟩ |
    ⟨t9,_,_,_,_,_,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · have hh : Valid ⟨((((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))), ((((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))+(((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+t8)), ((((((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+t8)), ((((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+t8)), ((((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))+(((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+t8)), .long⟩ := validOf (m := .banBoth) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1788 a b d g t0 t2 t8 w h7 h4 h3 h0 h2 h1 h5 u4
  · have hh : Valid ⟨((((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+t8)), ((((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))+(((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+t8)), ((((((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+t8)), ((((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+t8)), ((((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))), .long⟩ := validOf (m := .banBoth) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1790 a b d g t0 t2 t8 w h4 h7 u4 h1 h5 h2 h0 h3
  · exact d1792 a b d g t0 t2 t8 t9 w h3 h4 h5 c0 h0 h1 h2 c5
  · exact t
  · exact d1794 a b d g t0 t2 t8 w c3 h1 h3 h0 h5 h4 h6 h2
  · exact d1796 a b d g t0 t2 t8 w c3 h4 h6 h0 h2 h3 h5 h1


private theorem d1808 (a b d g t0 t2 t9 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : ((b+(a+b+t0)) ≤ t2))
  (h4 : (((b+(b+(a+b+t0))+t2)) < ((((w+t0))+t2))+(((g+(a+b+t0))))))
  (h5 : (3*((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(((g+(a+b+t0))))+2*((((d+t0))+t2)) < 2*(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))+(((g+(a+b+t0)))) < 2*(b+(b+(b+(a+b+t0))+t2))))
  (h6 : ((((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))) < (((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))))
  (h7 : ((((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))+t9 < (((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))+(((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))))
  (tree : Walk 1 .banBothL ⟨((((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))), ((((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))+(((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))+t9), ((((((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))+t9), ((((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))+t9), ((((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))+(((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))+t9), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t10,_,_,_,_,c4,t⟩ |
    ⟨t10,f10,_,_,c2,_,_,_,t⟩ |
    ⟨t10,_,_,_,_,_,_,t⟩ |
    ⟨t10,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d1810 a b d g t0 t2 t9 w h5 h1 h7 h4 h0 h2 h3 h6 c2
  · exact d1812 a b d g t0 t2 t9 w h1 h5 h4 h0 c2 h7 h6 h2 h3
  · exact d1814 a b d g t0 t2 t9 w h1 h0 h4 c0 h2 h5 h3
  · exact d1816 a b d g t0 t2 t9 w h0 h5 h7 h4 h6 h1 h3 h2 c4
  · exact d1818 a b d g t0 t2 t9 w h1 c2 h5 h4 h0 h3 h2
  · exact t
  · exact t
  · exact d1820 a b d g t0 t2 t9 w h1 h2 h4 h3 h5 h0 c0
  · exact d1822 a b g t0 t2 t9 w c1 h6
  · exact d1824 a b g t0 t2 t9 w c1 h6


private theorem d1797 (a b d g t0 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : ((b+(a+b+t0)) ≤ t2))
  (h4 : (((b+(b+(a+b+t0))+t2)) < ((((w+t0))+t2))+(((g+(a+b+t0))))))
  (h5 : (3*((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(((g+(a+b+t0))))+2*((((d+t0))+t2)) < 2*(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))+(((g+(a+b+t0)))) < 2*(b+(b+(b+(a+b+t0))+t2))))
  (tree : Walk 2 .banBoth ⟨(((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))), (((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))), (((((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))), (((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))), (((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t9,c0,c1,_,_,_,t⟩ |
    ⟨t9,f9,_,_,c2,_,_,_,t⟩ |
    ⟨t9,_,_,_,_,_,c5,t⟩ |
    ⟨t9,_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · have hh : Valid ⟨((((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))), ((((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))+(((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))), ((((((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))), ((((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))), ((((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))), .long⟩ := validOf (m := .banBoth) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1799 a b d g t0 t2 w h1 h4 h2 h3 h5 h0 u4
  · have hh : Valid ⟨((((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))), ((((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))+(((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))), ((((((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))), ((((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))), ((((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))+(((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))))), .long⟩ := validOf (m := .banBoth) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1801 a b d g t0 t2 w u4 h5 h3 h1 h0 h4 h2
  · exact d1803 a b g t0 t2 w c0 v3
  · exact d1805 a b d g t0 t2 t9 w c1 c0 h0 h2 h1 h5 h3 h4
  · exact d1807 a b g t0 t2 w v3 c2
  · exact d1808 a b d g t0 t2 t9 w h0 h1 h2 h3 h4 h5 v3 c5 t
  · exact d1826 a b g t0 t2 w v3 c2
  · exact d1828 a b d g t0 t2 w c2
  · exact d1830 a b d g t0 t2 w c3
  · exact d1832 a b d g t0 t2 w c3


private theorem d1773 (a b d g t0 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : ((b+(a+b+t0)) ≤ t2))
  (h4 : (((b+(b+(a+b+t0))+t2)) < ((((w+t0))+t2))+(((g+(a+b+t0))))))
  (h5 : (3*((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(((g+(a+b+t0))))+2*((((d+t0))+t2)) < 2*(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))+(((g+(a+b+t0)))) < 2*(b+(b+(b+(a+b+t0))+t2))))
  (tree : Walk 3 .banBoth ⟨((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))), ((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))), ((((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))), ((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))), ((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t8,_,_,c2,_,_,t⟩ |
    ⟨t8,f8,c0,c1,_,_,_,_,t⟩ |
    ⟨t8,_,_,c2,_,_,_,t⟩ |
    ⟨t8,c0,c1,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d1775 a b d g t0 t2 w h0 h5 c0 h3 h4 h1 h2
  · exact d1777 a b d g t0 t2 w h4 c0 h5 h2 h1 h3 h0
  · have hh : Valid ⟨(((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))), (((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))+((((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))))+(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))), (((((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))), (((((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))), (((((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))))), .short⟩ := validOf (m := .banBoth) (n := 2) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1779 a b d g t0 t2 w h2 h3 h5 u4 h4 h1 h0
  · exact d1781 a b d g t0 t2 w h4 h1 h3 h5 c2 h0 h2
  · exact d1783 a b d g t0 t2 t8 w h0 h4 h3 h1 h2 c0 h5 c1
  · exact d1785 a b d g t0 t2 w h0 h2 c2 h3 h4 h5 h1
  · exact d1786 a b d g t0 t2 t8 w h0 h1 h2 h3 h4 h5 c0 c1 t
  · exact d1797 a b d g t0 t2 w h0 h1 h2 h3 h4 h5 t
  · exact d1834 a b d g t0 t2 w h1 h2 h4 c0 h0 h5 h3
  · exact d1836 a b d g t0 t2 w h0 h5 c0 h2 h4 h1 h3


private theorem d1772 (a b d g t0 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : ((b+(a+b+t0)) ≤ t2))
  (h4 : (((b+(b+(a+b+t0))+t2)) < ((((w+t0))+t2))+(((g+(a+b+t0))))))
  (h5 : (3*((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(((g+(a+b+t0))))+2*((((d+t0))+t2)) < 2*(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))+(((g+(a+b+t0)))) < 2*(b+(b+(b+(a+b+t0))+t2))))
  (tree : Walk 4 .banBothV ⟨(((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))), (((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))), (((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))), (((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))), (((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))), .forced⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t7,c0,c1,_,_,_,t⟩ |
    ⟨t7,c0,_,_,_,_,c5,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · exact d1773 a b d g t0 t2 w h0 h1 h2 h3 h4 h5 t
  · exact t
  · exact d1838 a b d g t0 t2 t7 w h0 c1 c0 h5 h1 h3 h4 h2
  · exact d1840 a b d g t0 t2 t7 w h0 c5 h5 h1 c0 h4 h3 h2
  · exact d1842 a b d g t0 t2 w c3
  · exact d1844 a b d g t0 t2 w c3


private theorem d1702 (a b d g t0 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : ((b+(a+b+t0)) ≤ t2))
  (h4 : (((b+(b+(a+b+t0))+t2)) < ((((w+t0))+t2))+(((g+(a+b+t0))))))
  (h5 : (3*((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(((g+(a+b+t0))))+2*((((d+t0))+t2)) < 2*(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))+(((g+(a+b+t0)))) < 2*(b+(b+(b+(a+b+t0))+t2))))
  (tree : Walk 5 .banBoth ⟨((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))), ((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))), ((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))), ((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2)))), (((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2)))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t6,c0,c1,_,_,_,t⟩ |
    ⟨t6,f6,_,_,c2,_,_,_,t⟩ |
    ⟨t6,c0,_,_,_,_,c5,t⟩ |
    ⟨t6,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,_,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · have hh : Valid ⟨(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))), (((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))), (((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))), (((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))), ((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1704 a b d g t0 t2 w h0 h1 u4 h3 h5 h2 h4
  · have hh : Valid ⟨(((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))), (((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))), (((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))), (((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))), ((((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1706 a b d g t0 t2 w h5 h1 h3 h4 h0 h2 u4
  · exact d1708 a b d g t0 t2 w c0 h3 h5 h1 h0 h2 h4
  · exact d1709 a b d g t0 t2 t6 w h0 h1 h2 h3 h4 h5 c0 c1 t
  · exact d1765 a b d g t0 t2 w h4 c2 h0 h3 h5 h2 h1
  · exact d1767 a b d g t0 t2 t6 w h3 h5 h0 h1 c0 h4 c5 h2
  · exact d1769 a b d g t0 t2 w h3 h5 c2 h2 h4 h0 h1
  · have hh : Valid ⟨(((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))), (((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))), (((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))), (((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))))), (((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,u3,_,_,_,_⟩ := hh
    exact d1771 a b g t0 t2 w u3 c0
  · exact d1772 a b d g t0 t2 w h0 h1 h2 h3 h4 h5 t
  · have hh : Valid ⟨(((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))), (((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))), (((((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))), (((((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))))+(((b+(b+(b+(a+b+t0))+t2)))+(((b+(b+(a+b+t0))+t2))))+((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))), (((((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))))), .long⟩ := validOf (m := .banBothV) (n := 4) t
    obtain ⟨_,_,_,u3,_,_,_,_⟩ := hh
    exact d1846 a b g t0 t2 w c4 u3


private theorem d1584 (a b d g t0 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (h3 : ((b+(a+b+t0)) ≤ t2))
  (h4 : (((b+(b+(a+b+t0))+t2)) < ((((w+t0))+t2))+(((g+(a+b+t0))))))
  (h5 : (3*((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(((g+(a+b+t0))))+2*((((d+t0))+t2)) < 2*(((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))) ∨ 3*(((((w+t0))+t2))+(b+(b+(b+(a+b+t0))+t2)))+(((g+(a+b+t0)))) < 2*(b+(b+(b+(a+b+t0))+t2))))
  (tree : Walk 6 .banBoth ⟨(((b+(b+(a+b+t0))+t2))), (((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))), (((((d+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))), (((((w+t0))+t2))+(((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))), ((b+(b+(b+(a+b+t0))+t2))), .forced⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t5,c0,c1,_,_,_,t⟩ |
    ⟨t5,c0,_,_,_,_,c5,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · exact d1585 a b d g t0 t2 w h0 h1 h2 h3 h4 h5 t
  · exact d1702 a b d g t0 t2 w h0 h1 h2 h3 h4 h5 t
  · exact d1848 a b d g t0 t2 t5 w h5 c0 h0 h2 h1 c1 h4 h3
  · exact d1850 a b d g t0 t2 t5 w c0 h0 h4 h1 h5 h2 h3 c5
  · exact d1852 a b d g t0 t2 w c3
  · exact d1854 a b d g t0 t2 w c3


private theorem d1526 (a b d g t0 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (a+g < w))
  (h4 : ((b+(a+b+t0)) ≤ t2))
  (tree : Walk 7 .banBoth ⟨((b+(b+(a+b+t0))+t2)), (b+(b+(b+(a+b+t0))+t2)), ((((d+t0))+t2)), ((((w+t0))+t2)), (((g+(a+b+t0)))), .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t4,c0,_,c2,_,_,c5,t⟩ |
    ⟨t4,c0,c1,c2,_,_,t⟩ |
    ⟨c0,_,_,c3,t⟩ |
    ⟨c0,_,_,c3,c4,t⟩
  · have hh : Valid ⟨(((b+(b+(a+b+t0))+t2))), (((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))), (((((d+t0))+t2))), (((((w+t0))+t2))), ((((g+(a+b+t0))))+(b+(b+(b+(a+b+t0))+t2))), .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1528 a b g t0 t2 w h2 h1 h0 h3 u4
  · have hh : Valid ⟨((b+(b+(b+(a+b+t0))+t2))), (((b+(b+(a+b+t0))+t2))+(b+(b+(b+(a+b+t0))+t2))), (((((d+t0))+t2))), (((((w+t0))+t2))), ((((g+(a+b+t0))))), .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1530 a b g t0 t2 w u4 h0 h3 h1 h2
  · exact d1532 a b g t0 t2 t4 w h1 h2 h0 c0 h3 c5 c2 h4
  · exact d1533 a b d g t0 t2 t4 w h0 h1 h2 h3 h4 c0 c1 c2 t
  · exact d1584 a b d g t0 t2 w h0 h1 h3 h4 c0 c3 t
  · exact d1856 a b d g t0 t2 w c3 h3 c4 h1 h0 c0 h4


private theorem d1104 (a b d g t0 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (3*w+t0+2*d < 2*(a+b) ∨ 3*(w+t0) < 2*b ∨ 3*(w+t0)+2*d < 2*(a+b+g)))
  (h4 : (a+g < w))
  (h5 : ((b+(a+b+t0)) < 2*((w+t0))))
  (h6 : ((b+(a+b+t0)) ≤ t2))
  (h7 : (3*((w+t0))+t2+2*((d+t0)) < 2*(b+(b+(a+b+t0))) ∨ 3*(((w+t0))+t2) < 2*(b+(a+b+t0)) ∨ 3*(((w+t0))+t2)+2*((d+t0)) < 2*(b+(b+(a+b+t0))+(g+(a+b+t0)))))
  (tree : Walk 8 .banBoth ⟨b, (b+(b+(a+b+t0))+t2), (((d+t0))+t2), (((w+t0))+t2), ((g+(a+b+t0))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t3,c0,c1,c2,_,_,t⟩ |
    ⟨t3,f3,c0,c1,_,_,_,_,t⟩ |
    ⟨t3,c0,c1,_,_,_,c5,t⟩ |
    ⟨t3,c0,c1,_,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,_,_,c3,t⟩ |
    ⟨c0,_,_,c3,_,t⟩
  · exact d1105 a b d g t0 t2 w h0 h1 h2 h3 h4 h6 h7 c0 t
  · exact d1381 a b d g t0 t2 w h0 h1 h2 h4 h6 c0 t
  · exact d1526 a b d g t0 t2 w h0 h1 h2 h4 h6 t
  · exact d1858 a b d g t0 t2 t3 w c2 h4 h6 c1 h1 c0 h2 h0
  · exact d1860 a b d g t0 t2 t3 w h0 h2 h1 h5 c1 c0 h6 h4
  · exact d1862 a b d g t0 t2 t3 w c1 c5 c0 h1 h0 h4 h2 h6
  · exact d1864 a b d g t0 t2 t3 w h2 h0 c0 c1 h5 h6 h4 h1
  · exact d1866 a b d g t0 t2 w h4 h6 h1 h0 h5 c2 h2
  · exact d1868 a b d g t0 t2 w h4 h0 c0 h1 c3 h6 h2
  · exact d1870 a b d g t0 t2 w h2 h0 h4 c3 h1 h6 c0


private theorem d1873 (a b d g t0 t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (a+g < w))
  (h4 : (b ≤ t2))
  (h5 : (3*((w+t0))+t2+2*((d+t0)) < 2*(b+(b+(a+b+t0))) ∨ 3*(((w+t0))+t2) < 2*(b+(a+b+t0)) ∨ 3*(((w+t0))+t2)+2*((d+t0)) < 2*(b+(b+(a+b+t0))+(g+(a+b+t0)))))
  (h6 : ((b+(a+b+t0))+t2 < ((w+t0))+(g+(a+b+t0))))
  (tree : Walk 8 .banBothL ⟨((b+(a+b+t0))), (b+(b+(a+b+t0))+t2), (((d+t0))+t2), (((w+t0))+t2), ((g+(a+b+t0))+b+t2), .long⟩) : False := by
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
  · have hh : Valid ⟨(((b+(a+b+t0)))), (((b+(a+b+t0)))+(b+(b+(a+b+t0))+t2)), ((((d+t0))+t2)), ((((w+t0))+t2)), (((g+(a+b+t0))+b+t2)), .long⟩ := validOf (m := .banBoth) (n := 7) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1875 a b d g t0 t2 w h1 u4 h0 h2 h6 h5 h3
  · have hh : Valid ⟨((b+(b+(a+b+t0))+t2)), (((b+(a+b+t0)))+(b+(b+(a+b+t0))+t2)), ((((d+t0))+t2)), ((((w+t0))+t2)), (((g+(a+b+t0))+b+t2)+((b+(a+b+t0)))), .long⟩ := validOf (m := .banBoth) (n := 7) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1877 a b d g t0 t2 w u4 h1 h5 h2 h6 h0 h3
  · exact d1879 a b g t0 t2 w h3 h6 h0 h4 h2 c0 h1
  · exact d1881 a b d g t0 t2 t3 w h2 h0 c4 h4 h3 c1 h1 c0 h6
  · exact d1883 a b g t0 t2 w h1 h4 h3 c2 h0 h2 h6
  · exact t
  · exact t
  · exact d1885 a b g t0 t2 w h3 h6 h1 c0 h2 h4 h0
  · exact d1887 a b g t0 t2 w c1 h2 h3 h1 h0
  · exact d1889 a b g t0 t2 w c1 h1 h3 h2 h0


private theorem d1097 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (0 < g))
  (h3 : (3*w+t0+2*d < 2*(a+b) ∨ 3*(w+t0) < 2*b ∨ 3*(w+t0)+2*d < 2*(a+b+g)))
  (h4 : (a+g < w))
  (tree : Walk 9 .banBoth ⟨b, (b+(a+b+t0)), ((d+t0)), ((w+t0)), (g+(a+b+t0)), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,v4,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t2,c0,c1,_,_,_,t⟩ |
    ⟨t2,f2,_,_,c2,_,_,_,t⟩ |
    ⟨t2,c0,c1,_,_,_,c5,t⟩ |
    ⟨t2,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨b, (b+(b+(a+b+t0))), (((d+t0))), (((w+t0))), ((g+(a+b+t0))), .long⟩ := validOf (m := .banBoth) (n := 8) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1099 a b d g t0 w h4 h3 h0 h2 h1 u4
  · have hh : Valid ⟨((b+(a+b+t0))), (b+(b+(a+b+t0))), (((d+t0))), (((w+t0))), ((g+(a+b+t0))+b), .long⟩ := validOf (m := .banBoth) (n := 8) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1101 a b d g t0 w h0 h2 u4 h3 h1 h4
  · exact d1103 a b g t0 w h0 h4 h1 c0 h2
  · exact d1104 a b d g t0 t2 w h0 h1 h2 h3 h4 v4 c0 c1 t
  · exact d1872 a b g t0 w h2 c2 h0 h4 h1
  · exact d1873 a b d g t0 t2 w h0 h1 h2 h4 c0 c1 c5 t
  · exact d1891 a b g t0 w h2 h0 c2 h1 h4
  · exact d1893 a b g t0 w h0 h4 h2 c0 h1
  · exact d1895 a b g t0 w h1 h0 c1 h2
  · exact d1897 a b g t0 w h2 h0 h1 c1


private theorem d1898 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a+g < w))
  (tree : Walk 9 .banBoth ⟨((a+b+t0)), (b+(a+b+t0)), ((d+t0)), ((w+t0)), g, .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,v5,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t2,_,_,c2,_,_,t⟩ |
    ⟨t2,f2,_,_,c2,_,_,_,t⟩ |
    ⟨t2,_,_,c2,_,_,_,t⟩ |
    ⟨t2,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d1900 a b g t0 w h0 h2 h1 c0
  · exact d1902 a b g t0 w c0 h0 h2 h1
  · exact d1904 a b g t0 w v5 h1 c0 h0
  · exact d1906 a b g t0 w c2 h0 h2 h1
  · exact d1908 a b g t0 w h1 h0 c2 v5
  · exact d1910 a b g t0 w c2 h1 h0 h2
  · exact d1912 a b g t0 w h0 h1 v5 c2
  · exact d1914 a b g t0 w h0 c0 h1 v5
  · exact d1916 a b g t0 w h0 h1 h2 c0
  · exact d1918 a b g t0 w h0 c0 h1 h2


private theorem d1935 (a b d g t0 t3 w : Nat)
  (h0 : (0 < a))
  (h1 : (a ≤ t0))
  (h2 : (a+g < w))
  (h3 : (b < (w+t0)+g))
  (h4 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h5 : (b ≤ t3))
  (h6 : (3*(((w+t0)+g+(a+b+t0)))+t3+2*(((d+t0)+(a+b+t0))) < 2*(b+(b+(b+(a+b+t0)+(a+b+t0)))) ∨ 3*((((w+t0)+g+(a+b+t0)))+t3) < 2*(b+(b+(a+b+t0)+(a+b+t0))) ∨ 3*((((w+t0)+g+(a+b+t0)))+t3)+2*(((d+t0)+(a+b+t0))) < 2*(b+(b+(b+(a+b+t0)+(a+b+t0)))+(((a+b+t0))))))
  (tree : Walk 7 .banBothL ⟨((b+(b+(a+b+t0)+(a+b+t0)))), (b+(b+(b+(a+b+t0)+(a+b+t0)))+t3), ((((d+t0)+(a+b+t0)))+t3), ((((w+t0)+g+(a+b+t0)))+t3), ((((a+b+t0)))), .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t4,c0,_,_,_,_,c5,t⟩ |
    ⟨t4,_,_,_,_,_,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · have hh : Valid ⟨(((b+(b+(a+b+t0)+(a+b+t0))))), (((b+(b+(a+b+t0)+(a+b+t0))))+(b+(b+(b+(a+b+t0)+(a+b+t0)))+t3)), (((((d+t0)+(a+b+t0)))+t3)), (((((w+t0)+g+(a+b+t0)))+t3)), (((((a+b+t0))))+(b+(b+(b+(a+b+t0)+(a+b+t0)))+t3)), .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1937 a b d g t0 t3 w h6 h4 h0 u4 h2 h3 h1
  · have hh : Valid ⟨((b+(b+(b+(a+b+t0)+(a+b+t0)))+t3)), (((b+(b+(a+b+t0)+(a+b+t0))))+(b+(b+(b+(a+b+t0)+(a+b+t0)))+t3)), (((((d+t0)+(a+b+t0)))+t3)), (((((w+t0)+g+(a+b+t0)))+t3)), (((((a+b+t0))))), .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1939 a b d g t0 t3 w h0 h4 h3 u4 h6 h1 h2
  · exact d1941 a b d g t0 t3 t4 w h1 h0 c5 h2 h4 c0 h3
  · exact t
  · exact d1943 a b d g t0 t3 w h3 h0 c3 h1 h5
  · exact d1945 a b d g t0 t3 w h5 h0 h3 h1 c3


private theorem d1959 (a b d g t0 t6 w : Nat)
  (h0 : (a ≤ t0))
  (h1 : (a+g < w))
  (h2 : (b < (w+t0)+g))
  (h3 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h4 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (h5 : (b ≤ t6))
  (h6 : ((b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))+t6 < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))))))
  (tree : Walk 4 .banBothL ⟨((b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))), (b+(b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))+t6), (((((((d+t0)+(a+b+t0))))))+t6), (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))+t6), (((((b+(b+(a+b+t0)+(a+b+t0))))))+b+t6), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t7,_,_,_,_,c4,t⟩ |
    ⟨t7,f7,_,_,c2,_,_,_,t⟩ |
    ⟨t7,_,_,_,_,_,_,t⟩ |
    ⟨t7,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d1961 a b d g t0 t6 w h1 h5 h4 h3 h2 h0 h6 c2
  · exact d1963 a b d g t0 t6 w h1 h4 h0 h2 c2 h6 h3 h5
  · exact d1965 a b d g t0 t6 w h3 h1 h0 c0 h6 h2 h5
  · exact d1967 a b d g t0 t6 w h5 h2 h6 h0 h4 h1 h3 c4
  · exact d1969 a b d g t0 t6 w h5 h1 h2 h0 c2 h6 h3
  · exact t
  · exact t
  · exact d1971 a b d g t0 t6 w h1 h0 h2 h6 h5 h3 c0
  · exact d1973 a b g t0 t6 w c1 h4
  · exact d1975 a b g t0 t6 w h4 c1


private theorem d1948 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (a ≤ t0))
  (h2 : (a+g < w))
  (h3 : (b < (w+t0)+g))
  (h4 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h5 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (tree : Walk 5 .banBoth ⟨b, (b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))), ((((((d+t0)+(a+b+t0)))))), ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))), ((((b+(b+(a+b+t0)+(a+b+t0)))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,v4,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t6,c0,c1,_,_,_,t⟩ |
    ⟨t6,f6,_,_,c2,_,_,_,t⟩ |
    ⟨t6,c0,_,_,_,_,c5,t⟩ |
    ⟨t6,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · have hh : Valid ⟨b, (b+(b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))), (((((((d+t0)+(a+b+t0))))))), (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))), (((((b+(b+(a+b+t0)+(a+b+t0))))))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1950 a b d g t0 w h4 h3 h1 h2 u4
  · have hh : Valid ⟨((b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))), (b+(b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))))), (((((((d+t0)+(a+b+t0))))))), (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))))), (((((b+(b+(a+b+t0)+(a+b+t0))))))+b), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1952 a b d g t0 w h1 u4 h2 h4 h3
  · exact d1954 a b g t0 w c0 h5
  · exact d1956 a b d g t0 t6 w h4 c0 h3 c1 h1 h2 v4
  · exact d1958 a b g t0 w h5 c2
  · exact d1959 a b d g t0 t6 w h1 h2 h3 h4 h5 c0 c5 t
  · exact d1977 a b g t0 w c2 h5
  · exact d1979 a b g t0 w h5 c0
  · exact d1981 a b d g t0 w h0 h3 h2 h4 c1 h1
  · exact d1983 a b g t0 w h5 c4


private theorem d1984 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (a ≤ t0))
  (h2 : (a+g < w))
  (h3 : (b < (w+t0)+g))
  (h4 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h5 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (tree : Walk 5 .banBoth ⟨((b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))), (b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))), ((((((d+t0)+(a+b+t0)))))), ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))), ((((b+(b+(a+b+t0)+(a+b+t0)))))+b), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,v4,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,c1,_,t⟩ |
    ⟨_,c1,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t6,_,_,_,c3,_,t⟩ |
    ⟨t6,f6,_,_,c2,_,_,_,t⟩ |
    ⟨t6,_,_,_,c3,_,_,t⟩ |
    ⟨t6,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d1986 a b d g t0 w h1 c1 h2 h4 h3 h0
  · exact d1988 a b d g t0 w h3 h0 h1 h4 h2 c1
  · exact d1990 a b d g t0 w h3 h2 h1 h4 c0 v4
  · exact d1992 a b d g t0 w h1 h0 h4 h3 h2 c3
  · exact d1994 a b d g t0 w h3 c2 h2 v4 h1 h4
  · exact d1996 a b d g t0 w h2 h3 c3 h4 h1 h0
  · exact d1998 a b d g t0 w h4 h2 h1 v4 c2 h3
  · exact d2000 a b d g t0 w v4 h3 h4 h2 c0 h1
  · exact d2002 a b g t0 w h5 c1
  · exact d2004 a b g t0 w h5 c1


private theorem d2011 (a b d g t0 t5 w : Nat)
  (h0 : (0 < a))
  (h1 : (a ≤ t0))
  (h2 : (a+g < w))
  (h3 : (b < (w+t0)+g))
  (h4 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h5 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (h6 : ((b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))+t5 < (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0)))))))
  (tree : Walk 5 .banBothL ⟨((b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))), (b+(b+(b+(b+(b+(a+b+t0)+(a+b+t0)))))+t5), ((((((d+t0)+(a+b+t0)))))+t5), ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))))+t5), ((((b+(b+(a+b+t0)+(a+b+t0)))))+b+t5), .long⟩) : False := by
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
  · exact d2013 a b d g t0 t5 w h1 h4 h6 h3 h5 h0 h2 c2
  · exact d2015 a b d g t0 t5 w h6 c2 h3 h2 h5 h4 h0 h1
  · exact d2017 a b d g t0 t5 w c0 h2 h3 h0 h1 h4
  · exact d2019 a b d g t0 t5 w h0 h2 h1 h5 h6 h3 h4 c4
  · exact d2021 a b d g t0 t5 w c2 h2 h0 h1 h4 h3
  · exact t
  · exact t
  · exact d2023 a b d g t0 t5 w h0 h4 h1 h2 c0 h3
  · exact d2025 a b g t0 t5 w c1 h5
  · exact d2027 a b g t0 t5 w h5 c1


private theorem d1947 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (a ≤ t0))
  (h2 : (a+g < w))
  (h3 : (b < (w+t0)+g))
  (h4 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h5 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (tree : Walk 6 .banBoth ⟨b, (b+(b+(b+(b+(a+b+t0)+(a+b+t0))))), (((((d+t0)+(a+b+t0))))), (((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))), (((b+(b+(a+b+t0)+(a+b+t0))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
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
  · exact d1948 a b d g t0 w h0 h1 h2 h3 h4 h5 t
  · exact d1984 a b d g t0 w h0 h1 h2 h3 h4 h5 t
  · exact d2006 a b g t0 w h5 c0
  · exact d2008 a b d g t0 t5 w h1 h3 h0 h4 c1 c0 h2
  · exact d2010 a b g t0 w c2 h5
  · exact d2011 a b d g t0 t5 w h0 h1 h2 h3 h4 h5 c5 t
  · exact d2029 a b g t0 w h5 c2
  · exact d2031 a b g t0 w c0 h5
  · exact d2033 a b d g t0 w h4 h0 h3 h1 c1 h2
  · exact d2035 a b g t0 w c4 h5


private theorem d2036 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (a ≤ t0))
  (h2 : (a+g < w))
  (h3 : (b < (w+t0)+g))
  (h4 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h5 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (tree : Walk 6 .banBoth ⟨((b+(b+(b+(a+b+t0)+(a+b+t0))))), (b+(b+(b+(b+(a+b+t0)+(a+b+t0))))), (((((d+t0)+(a+b+t0))))), (((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))), (((b+(b+(a+b+t0)+(a+b+t0))))+b), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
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
  · exact d2038 a b g t0 w v3 h5 c2
  · exact d2040 a b g t0 w c2 h5 v3
  · exact d2042 a b d g t0 w h2 c0 h4 h0 h3 h1
  · exact d2044 a b g t0 w h5 v3 c4
  · exact d2046 a b d g t0 w h0 h2 h1 c2 h3 h4
  · exact d2048 a b g t0 w c4 h5 v3
  · exact d2050 a b d g t0 w h3 h0 h1 h2 h4 c2
  · exact d2052 a b d g t0 w c0 h1 h2 h0 h3 h4
  · exact d2054 a b g t0 w h5 c1
  · exact d2056 a b g t0 w c1 h5


private theorem d2063 (a b d g t0 t4 w : Nat)
  (h0 : (0 < a))
  (h1 : (a ≤ t0))
  (h2 : (a+g < w))
  (h3 : (b < (w+t0)+g))
  (h4 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h5 : (((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))) < (b+(b+(b+(a+b+t0)+(a+b+t0))))))
  (h6 : ((b+(b+(b+(a+b+t0)+(a+b+t0))))+t4 < ((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+((b+(b+(a+b+t0)+(a+b+t0))))))
  (tree : Walk 6 .banBothL ⟨((b+(b+(b+(a+b+t0)+(a+b+t0))))), (b+(b+(b+(b+(a+b+t0)+(a+b+t0))))+t4), (((((d+t0)+(a+b+t0))))+t4), (((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+t4), (((b+(b+(a+b+t0)+(a+b+t0))))+b+t4), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t5,c0,c1,_,_,c4,t⟩ |
    ⟨t5,f5,_,_,c2,_,_,_,t⟩ |
    ⟨t5,_,_,_,_,_,_,t⟩ |
    ⟨t5,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨(((b+(b+(b+(a+b+t0)+(a+b+t0)))))), (((b+(b+(b+(a+b+t0)+(a+b+t0)))))+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))+t4)), ((((((d+t0)+(a+b+t0))))+t4)), ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+t4)), ((((b+(b+(a+b+t0)+(a+b+t0))))+b+t4)), .long⟩ := validOf (m := .banBoth) (n := 5) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2065 a b d g t0 t4 w h4 h1 h5 h6 h2 h3 c2 u4
  · have hh : Valid ⟨((b+(b+(b+(b+(a+b+t0)+(a+b+t0))))+t4)), (((b+(b+(b+(a+b+t0)+(a+b+t0)))))+(b+(b+(b+(b+(a+b+t0)+(a+b+t0))))+t4)), ((((((d+t0)+(a+b+t0))))+t4)), ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))))+t4)), ((((b+(b+(a+b+t0)+(a+b+t0))))+b+t4)+((b+(b+(b+(a+b+t0)+(a+b+t0)))))), .long⟩ := validOf (m := .banBoth) (n := 5) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2067 a b d g t0 t4 w h1 h6 c2 h2 u4 h5 h4 h3
  · exact d2069 a b d g t0 t4 w h4 h0 h3 h1 h2 c0
  · exact d2071 a b d g t0 t4 t5 w h2 h3 h1 h5 c1 c0 h4 h6 c4
  · exact d2073 a b d g t0 t4 w h4 h2 h1 h0 h3 c2
  · exact t
  · exact t
  · exact d2075 a b d g t0 t4 w h0 h4 h3 c0 h1 h2
  · exact d2077 a b g t0 t4 w h5 c1
  · exact d2079 a b g t0 t4 w c1 h5


private theorem d1946 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (a ≤ t0))
  (h2 : (a+g < w))
  (h3 : (b < (w+t0)+g))
  (h4 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (tree : Walk 7 .banBoth ⟨b, (b+(b+(b+(a+b+t0)+(a+b+t0)))), ((((d+t0)+(a+b+t0)))), ((((w+t0)+g+(a+b+t0)))+(((a+b+t0)))), ((b+(b+(a+b+t0)+(a+b+t0)))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t4,c0,c1,_,_,_,t⟩ |
    ⟨t4,f4,_,_,c2,_,_,_,t⟩ |
    ⟨t4,_,_,_,_,_,c5,t⟩ |
    ⟨t4,_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · exact d1947 a b d g t0 w h0 h1 h2 h3 h4 v3 t
  · exact d2036 a b d g t0 w h0 h1 h2 h3 h4 v3 t
  · exact d2058 a b g t0 w v3 c0
  · exact d2060 a b d g t0 t4 w h4 h3 c0 h1 h2 c1 h0
  · exact d2062 a b g t0 w c2 v3
  · exact d2063 a b d g t0 t4 w h0 h1 h2 h3 h4 v3 c5 t
  · exact d2081 a b g t0 w c2 v3
  · exact d2083 a b d g t0 w c2
  · exact d2085 a b d g t0 w c3
  · exact d2087 a b d g t0 w c3


private theorem d1922 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (a ≤ t0))
  (h2 : (a+g < w))
  (h3 : (b < (w+t0)+g))
  (h4 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (tree : Walk 8 .banBoth ⟨b, (b+(b+(a+b+t0)+(a+b+t0))), (((d+t0)+(a+b+t0))), (((w+t0)+g+(a+b+t0))), (((a+b+t0))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t3,_,_,c2,_,_,t⟩ |
    ⟨t3,f3,c0,c1,_,_,_,_,t⟩ |
    ⟨t3,_,_,c2,_,_,_,t⟩ |
    ⟨t3,c0,c1,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d1924 a b d g t0 w c0 h3 h0 h2 h1 h4
  · exact d1926 a b d g t0 w h4 h0 h2 h1 h3 c0
  · have hh : Valid ⟨((b+(b+(a+b+t0)+(a+b+t0)))), (b+(b+(b+(a+b+t0)+(a+b+t0)))), ((((d+t0)+(a+b+t0)))), ((((w+t0)+g+(a+b+t0)))), ((((a+b+t0)))), .short⟩ := validOf (m := .banBoth) (n := 7) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d1928 a b d g t0 w u4 h2 h4 h1 h0
  · exact d1930 a b d g t0 w h2 h4 h3 c2 h1 h0
  · exact d1932 a b d g t0 t3 w h0 c1 c0 h1 h2 h3 h4
  · exact d1934 a b d g t0 w h0 c2 h3 h4 h1 h2
  · exact d1935 a b d g t0 t3 w h0 h1 h2 h3 h4 c0 c1 t
  · exact d1946 a b d g t0 w h0 h1 h2 h3 h4 t
  · exact d2089 a b d g t0 w h2 h0 c0 h1 h4 h3
  · exact d2091 a b d g t0 w h1 h0 h2 h4 c0 h3


private theorem d2126 (a b d g t0 t3 t6 w : Nat)
  (h0 : (0 < a))
  (h1 : (a ≤ t0))
  (h2 : (a+g < w))
  (h3 : (b < (w+t0)+g))
  (h4 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h5 : ((((((w+t0)+g+(a+b+t0)))+t3)+((((a+b+t0))+b))) < ((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3))))
  (h6 : ((((((b+(a+b+t0)+(a+b+t0)))))) ≤ t6))
  (h7 : (3*((((((w+t0)+g+(a+b+t0)))+t3)+((((a+b+t0))+b))))+t6+2*((((((d+t0)+(a+b+t0)))+t3))) < 2*((((((b+(a+b+t0)+(a+b+t0))))))+(((((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)))) ∨ 3*(((((((w+t0)+g+(a+b+t0)))+t3)+((((a+b+t0))+b))))+t6) < 2*(((((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3))) ∨ 3*(((((((w+t0)+g+(a+b+t0)))+t3)+((((a+b+t0))+b))))+t6)+2*((((((d+t0)+(a+b+t0)))+t3))) < 2*((((((b+(a+b+t0)+(a+b+t0))))))+(((((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)))+(((((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3))))))
  (h8 : ((((((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)))+t6 < ((((((w+t0)+g+(a+b+t0)))+t3)+((((a+b+t0))+b))))+(((((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)))))
  (tree : Walk 4 .banBothL ⟨((((((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)))), ((((((b+(a+b+t0)+(a+b+t0))))))+(((((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)))+t6), (((((((d+t0)+(a+b+t0)))+t3)))+t6), (((((((w+t0)+g+(a+b+t0)))+t3)+((((a+b+t0))+b))))+t6), ((((((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)))+(((((b+(a+b+t0)+(a+b+t0))))))+t6), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t7,c0,c1,_,_,c4,t⟩ |
    ⟨t7,f7,_,_,c2,_,_,_,t⟩ |
    ⟨t7,_,_,_,_,_,_,t⟩ |
    ⟨t7,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨(((((((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3))))), (((((((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3))))+((((((b+(a+b+t0)+(a+b+t0))))))+(((((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)))+t6)), ((((((((d+t0)+(a+b+t0)))+t3)))+t6)), ((((((((w+t0)+g+(a+b+t0)))+t3)+((((a+b+t0))+b))))+t6)), (((((((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)))+(((((b+(a+b+t0)+(a+b+t0))))))+t6)), .long⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2128 a b d g t0 t3 t6 w h7 h1 h2 h4 h0 h8 h3 u4
  · have hh : Valid ⟨(((((((b+(a+b+t0)+(a+b+t0))))))+(((((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)))+t6)), (((((((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3))))+((((((b+(a+b+t0)+(a+b+t0))))))+(((((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)))+t6)), ((((((((d+t0)+(a+b+t0)))+t3)))+t6)), ((((((((w+t0)+g+(a+b+t0)))+t3)+((((a+b+t0))+b))))+t6)), (((((((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)))+(((((b+(a+b+t0)+(a+b+t0))))))+t6)+((((((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3))))), .long⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2130 a b d g t0 t3 t6 w h7 u4 h3 h1 h8 h0 h2 h4
  · exact d2132 a b d g t0 t3 t6 w h8 h6 h3 h0 h1 h2 c0 h4
  · exact d2134 a b d g t0 t3 t6 t7 w h3 h5 h4 c0 h1 c1 h0 h2 h8 c4
  · exact d2136 a b d g t0 t3 t6 w c2 h6 h8 h1 h0 h2 h3 h4
  · exact t
  · exact t
  · exact d2138 a b d g t0 t3 t6 w c0 h0 h3 h6 h4 h2 h8 h1
  · exact d2140 a b g t0 t3 t6 w c1 h5
  · exact d2142 a b g t0 t3 t6 w c1 h5


private theorem d2115 (a b d g t0 t3 w : Nat)
  (h0 : (0 < a))
  (h1 : (a ≤ t0))
  (h2 : (a+g < w))
  (h3 : (b < (w+t0)+g))
  (h4 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h5 : (3*((((w+t0)+g+(a+b+t0)))+t3)+((((a+b+t0))+b))+2*((((d+t0)+(a+b+t0)))+t3) < 2*((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)) ∨ 3*((((w+t0)+g+(a+b+t0)))+t3)+((((a+b+t0))+b)) < 2*(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)))
  (h6 : ((((((w+t0)+g+(a+b+t0)))+t3)+((((a+b+t0))+b))) < ((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3))))
  (tree : Walk 5 .banBoth ⟨(((((b+(a+b+t0)+(a+b+t0)))))), (((((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3))), ((((((d+t0)+(a+b+t0)))+t3))), ((((((w+t0)+g+(a+b+t0)))+t3)+((((a+b+t0))+b)))), (((((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,v4,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t6,c0,c1,_,_,_,t⟩ |
    ⟨t6,f6,_,_,c2,_,_,_,t⟩ |
    ⟨t6,c0,c1,_,_,_,c5,t⟩ |
    ⟨t6,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · have hh : Valid ⟨((((((b+(a+b+t0)+(a+b+t0))))))), ((((((b+(a+b+t0)+(a+b+t0))))))+(((((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)))), (((((((d+t0)+(a+b+t0)))+t3)))), (((((((w+t0)+g+(a+b+t0)))+t3)+((((a+b+t0))+b))))), ((((((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2117 a b d g t0 t3 w h5 h4 h0 h1 h2 h3 u4
  · have hh : Valid ⟨((((((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)))), ((((((b+(a+b+t0)+(a+b+t0))))))+(((((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)))), (((((((d+t0)+(a+b+t0)))+t3)))), (((((((w+t0)+g+(a+b+t0)))+t3)+((((a+b+t0))+b))))), ((((((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)))+(((((b+(a+b+t0)+(a+b+t0))))))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2119 a b d g t0 t3 w u4 h5 h2 h0 h1 h4 h3
  · exact d2121 a b g t0 t3 w c0 h6
  · exact d2123 a b d g t0 t3 t6 w v4 h2 h3 h4 h1 c0 h0 c1
  · exact d2125 a b g t0 t3 w c2 h6
  · exact d2126 a b d g t0 t3 t6 w h0 h1 h2 h3 h4 h6 c0 c1 c5 t
  · exact d2144 a b g t0 t3 w h6 c2
  · exact d2146 a b g t0 t3 w h6 c0
  · exact d2148 a b d g t0 t3 w h3 h4 c1 h0 h2 h1
  · exact d2150 a b g t0 t3 w c4 h6


private theorem d2151 (a b d g t0 t3 w : Nat)
  (h0 : (0 < a))
  (h1 : (a ≤ t0))
  (h2 : (a+g < w))
  (h3 : (b < (w+t0)+g))
  (h4 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h5 : ((((((w+t0)+g+(a+b+t0)))+t3)+((((a+b+t0))+b))) < ((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3))))
  (tree : Walk 5 .banBoth ⟨(((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3))), (((((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3))), ((((((d+t0)+(a+b+t0)))+t3))), ((((((w+t0)+g+(a+b+t0)))+t3)+((((a+b+t0))+b)))), (((((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3))+((((b+(a+b+t0)+(a+b+t0)))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,v4,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t6,_,_,_,_,c4,t⟩ |
    ⟨t6,f6,_,_,c2,_,_,_,t⟩ |
    ⟨t6,_,_,_,_,c4,_,t⟩ |
    ⟨t6,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d2153 a b g t0 t3 w c2 v3 h5
  · exact d2155 a b g t0 t3 w h5 c2 v3
  · exact d2157 a b d g t0 t3 w h4 c0 h0 h2 v4 h1 h3
  · exact d2159 a b g t0 t3 w h5 v3 c4
  · exact d2161 a b d g t0 t3 w v4 h0 h2 h4 h1 h3 c2
  · exact d2163 a b g t0 t3 w c4 v3 h5
  · exact d2165 a b d g t0 t3 w h3 h0 h4 c2 h2 h1 v4
  · exact d2167 a b d g t0 t3 w h3 h4 h0 v4 c0 h2 h1
  · exact d2169 a b g t0 t3 w c1 h5
  · exact d2171 a b g t0 t3 w c1 h5


private theorem d2178 (a b d g t0 t3 t5 w : Nat)
  (h0 : (0 < a))
  (h1 : (a ≤ t0))
  (h2 : (a+g < w))
  (h3 : (b < (w+t0)+g))
  (h4 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h5 : ((b+(b+(a+b+t0)+(a+b+t0))) ≤ t3))
  (h6 : ((((((w+t0)+g+(a+b+t0)))+t3)+((((a+b+t0))+b))) < ((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3))))
  (h7 : (3*(((((w+t0)+g+(a+b+t0)))+t3)+((((a+b+t0))+b)))+t5+2*(((((d+t0)+(a+b+t0)))+t3)) < 2*(((((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3))) ∨ 3*((((((w+t0)+g+(a+b+t0)))+t3)+((((a+b+t0))+b)))+t5) < 2*((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)) ∨ 3*((((((w+t0)+g+(a+b+t0)))+t3)+((((a+b+t0))+b)))+t5)+2*(((((d+t0)+(a+b+t0)))+t3)) < 2*(((((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3))+((((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)))))
  (h8 : (((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3))+t5 < (((((w+t0)+g+(a+b+t0)))+t3)+((((a+b+t0))+b)))+((((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3))))
  (tree : Walk 5 .banBothL ⟨(((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3))), (((((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3))+t5), ((((((d+t0)+(a+b+t0)))+t3))+t5), ((((((w+t0)+g+(a+b+t0)))+t3)+((((a+b+t0))+b)))+t5), (((((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3))+((((b+(a+b+t0)+(a+b+t0)))))+t5), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t6,c0,c1,_,_,c4,t⟩ |
    ⟨t6,f6,_,_,c2,_,_,_,t⟩ |
    ⟨t6,_,_,_,_,_,_,t⟩ |
    ⟨t6,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨((((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)))), ((((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)))+(((((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3))+t5)), (((((((d+t0)+(a+b+t0)))+t3))+t5)), (((((((w+t0)+g+(a+b+t0)))+t3)+((((a+b+t0))+b)))+t5)), ((((((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3))+((((b+(a+b+t0)+(a+b+t0)))))+t5)), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2180 a b d g t0 t3 t5 w h2 h8 h7 h0 h4 h1 h3 u4
  · have hh : Valid ⟨((((((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3))+t5)), ((((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)))+(((((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3))+t5)), (((((((d+t0)+(a+b+t0)))+t3))+t5)), (((((((w+t0)+g+(a+b+t0)))+t3)+((((a+b+t0))+b)))+t5)), ((((((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3))+((((b+(a+b+t0)+(a+b+t0)))))+t5)+(((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2182 a b d g t0 t3 t5 w h2 h0 u4 h7 h8 h1 h4 h3
  · exact d2184 a b d g t0 t3 t5 w c0 h5 h1 h4 h3 h0 h2
  · exact d2186 a b d g t0 t3 t5 t6 w h1 h3 c1 h2 c0 h8 h6 h4 h0 c4
  · exact d2188 a b d g t0 t3 t5 w h4 h0 h2 c2 h5 h1 h3
  · exact t
  · exact t
  · exact d2190 a b d g t0 t3 t5 w c0 h1 h4 h2 h5 h0 h3
  · exact d2192 a b g t0 t3 t5 w h6 c1
  · exact d2194 a b g t0 t3 t5 w h6 c1


private theorem d2114 (a b d g t0 t3 w : Nat)
  (h0 : (0 < a))
  (h1 : (a ≤ t0))
  (h2 : (a+g < w))
  (h3 : (b < (w+t0)+g))
  (h4 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h5 : ((b+(b+(a+b+t0)+(a+b+t0))) ≤ t3))
  (h6 : (3*((((w+t0)+g+(a+b+t0)))+t3)+((((a+b+t0))+b))+2*((((d+t0)+(a+b+t0)))+t3) < 2*((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)) ∨ 3*((((w+t0)+g+(a+b+t0)))+t3)+((((a+b+t0))+b)) < 2*(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)))
  (tree : Walk 6 .banBoth ⟨((((b+(a+b+t0)+(a+b+t0))))), ((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)), (((((d+t0)+(a+b+t0)))+t3)), (((((w+t0)+g+(a+b+t0)))+t3)+((((a+b+t0))+b))), ((((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t5,c0,c1,_,_,_,t⟩ |
    ⟨t5,f5,_,_,c2,_,_,_,t⟩ |
    ⟨t5,_,c1,_,_,_,c5,t⟩ |
    ⟨t5,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · exact d2115 a b d g t0 t3 w h0 h1 h2 h3 h4 h6 v3 t
  · exact d2151 a b d g t0 t3 w h0 h1 h2 h3 h4 v3 t
  · exact d2173 a b g t0 t3 w v3 c0
  · exact d2175 a b d g t0 t3 t5 w h0 c1 c0 h4 h1 h3 h2 h5
  · exact d2177 a b g t0 t3 w v3 c2
  · exact d2178 a b d g t0 t3 t5 w h0 h1 h2 h3 h4 h5 v3 c1 c5 t
  · exact d2196 a b g t0 t3 w v3 c2
  · exact d2198 a b g t0 t3 w c0 v3
  · exact d2200 a b d g t0 t3 w c1 h1 h3 h4 h2 h0
  · exact d2202 a b g t0 t3 w c4 v3


private theorem d2099 (a b d g t0 t3 w : Nat)
  (h0 : (0 < a))
  (h1 : (a ≤ t0))
  (h2 : (a+g < w))
  (h3 : (b < (w+t0)+g))
  (h4 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h5 : ((b+(b+(a+b+t0)+(a+b+t0))) ≤ t3))
  (h6 : (3*(((w+t0)+g+(a+b+t0)))+t3+2*(((d+t0)+(a+b+t0))) < 2*(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))) ∨ 3*((((w+t0)+g+(a+b+t0)))+t3) < 2*(b+(b+(a+b+t0)+(a+b+t0))) ∨ 3*((((w+t0)+g+(a+b+t0)))+t3)+2*(((d+t0)+(a+b+t0))) < 2*(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+(((a+b+t0))+b))))
  (tree : Walk 7 .banBoth ⟨(((b+(a+b+t0)+(a+b+t0)))), (((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3), ((((d+t0)+(a+b+t0)))+t3), ((((w+t0)+g+(a+b+t0)))+t3), ((((a+b+t0))+b)), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t4,_,_,c2,_,_,t⟩ |
    ⟨t4,f4,c0,c1,_,_,_,_,t⟩ |
    ⟨t4,_,_,c2,_,_,_,t⟩ |
    ⟨t4,c0,c1,_,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d2101 a b d g t0 t3 w h0 h1 h4 c0 h2 h3
  · exact d2103 a b d g t0 t3 w h4 c0 h1 h3 h2 h0
  · have hh : Valid ⟨((((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)), ((((b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+t3)), (((((d+t0)+(a+b+t0)))+t3)), (((((w+t0)+g+(a+b+t0)))+t3)), (((((a+b+t0))+b))), .short⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2105 a b d g t0 t3 w u4 h1 h0 h4 h6 h2 h3
  · exact d2107 a b d g t0 t3 w h2 h1 h4 c2 h3 h0
  · exact d2109 a b d g t0 t3 t4 w h2 h5 h3 c0 h4 h0 c1 h1
  · exact d2111 a b d g t0 t3 w h1 h4 h0 c2 h3 h2
  · exact d2113 a b d g t0 t3 t4 w c0 h0 h5 h2 h1 h4 h3 c1
  · exact d2114 a b d g t0 t3 w h0 h1 h2 h3 h4 h5 c2 t
  · exact d2204 a b d g t0 t3 w h4 h3 h2 h1 c0 h0
  · exact d2206 a b d g t0 t3 w h0 h3 h2 h1 h4 c0


private theorem d2229 (a b d g t0 t5 w : Nat)
  (h0 : (0 < a))
  (h1 : (a ≤ t0))
  (h2 : (a+g < w))
  (h3 : (b < (w+t0)+g))
  (h4 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h5 : ((((b+(b+(a+b+t0)+(a+b+t0))))) ≤ t5))
  (h6 : (3*(((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+t5+2*(((((d+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))) < 2*((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))) ∨ 3*((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+t5) < 2*(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))) ∨ 3*((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+t5)+2*(((((d+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))) < 2*((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))))))
  (tree : Walk 5 .banBothL ⟨((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))), ((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))+t5), ((((((d+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))+t5), ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+t5), (((((b+(a+b+t0)+(a+b+t0)))))), .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t6,c0,_,_,_,_,c5,t⟩ |
    ⟨t6,_,_,_,_,_,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · have hh : Valid ⟨(((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))), (((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))+t5)), (((((((d+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))+t5)), (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+t5)), ((((((b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))+t5)), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2231 a b d g t0 t5 w h0 h1 h2 h6 h4 h3 u4
  · have hh : Valid ⟨(((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))+t5)), (((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))+t5)), (((((((d+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))+t5)), (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+t5)), ((((((b+(a+b+t0)+(a+b+t0))))))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2233 a b d g t0 t5 w h2 h4 u4 h6 h0 h1 h3
  · exact d2235 a b d g t0 t5 t6 w h1 h2 c0 h0 h4 h3 c5
  · exact t
  · exact d2237 a b d g t0 t5 w h0 c3 h2 h5 h4 h1 h3
  · exact d2239 a b d g t0 t5 w c3 h1 h2 h3 h4 h0 h5


private theorem d2251 (a b d g t0 t6 w : Nat)
  (h0 : (0 < a))
  (h1 : (a ≤ t0))
  (h2 : (a+g < w))
  (h3 : (b < (w+t0)+g))
  (h4 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (h5 : (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0)))))) < ((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))))
  (h6 : (((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))+t6 < ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))))
  (tree : Walk 4 .banBothL ⟨(((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))), (((((b+(b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))+t6), (((((((d+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))+t6), (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))))+t6), (((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))))+t6), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t7,_,_,_,_,c4,t⟩ |
    ⟨t7,f7,_,_,c2,_,_,_,t⟩ |
    ⟨t7,_,_,_,_,_,_,t⟩ |
    ⟨t7,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d2253 a b d g t0 t6 w h6 h4 h5 h0 h1 h2 h3 c2
  · exact d2255 a b d g t0 t6 w h0 c2 h2 h5 h4 h6 h1 h3
  · exact d2257 a b d g t0 t6 w c0 h4 h1 h0 h2 h3
  · exact d2259 a b d g t0 t6 w h5 h6 h1 h3 h4 h0 h2 c4
  · exact d2261 a b d g t0 t6 w h0 c2 h2 h1 h3 h4
  · exact t
  · exact t
  · exact d2263 a b d g t0 t6 w h4 h1 c0 h0 h2 h3
  · exact d2265 a b g t0 t6 w c1 h5
  · exact d2267 a b g t0 t6 w c1 h5


private theorem d2240 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (a ≤ t0))
  (h2 : (a+g < w))
  (h3 : (b < (w+t0)+g))
  (h4 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (tree : Walk 5 .banBoth ⟨((((b+(b+(a+b+t0)+(a+b+t0)))))), ((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))), ((((((d+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))), ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0)))))), ((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t6,c0,c1,_,_,_,t⟩ |
    ⟨t6,f6,_,_,c2,_,_,_,t⟩ |
    ⟨t6,_,_,_,_,_,c5,t⟩ |
    ⟨t6,_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · have hh : Valid ⟨(((((b+(b+(a+b+t0)+(a+b+t0))))))), (((((b+(b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))), (((((((d+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))), (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))))), (((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2242 a b d g t0 w h4 h1 h0 u4 h2 h3
  · have hh : Valid ⟨(((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))), (((((b+(b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))), (((((((d+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))), (((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))+((((b+(a+b+t0)+(a+b+t0))))))), (((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))))+((((b+(b+(a+b+t0)+(a+b+t0))))))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2244 a b d g t0 w h1 h4 h3 u4 h0 h2
  · exact d2246 a b g t0 w v3 c0
  · exact d2248 a b d g t0 t6 w c0 h4 h0 h1 h2 h3 c1
  · exact d2250 a b g t0 w v3 c2
  · exact d2251 a b d g t0 t6 w h0 h1 h2 h3 h4 v3 c5 t
  · exact d2269 a b g t0 w v3 c2
  · exact d2271 a b d g t0 w c2
  · exact d2273 a b d g t0 w c3
  · exact d2275 a b d g t0 w c3


private theorem d2216 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (a ≤ t0))
  (h2 : (a+g < w))
  (h3 : (b < (w+t0)+g))
  (h4 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (tree : Walk 6 .banBoth ⟨(((b+(b+(a+b+t0)+(a+b+t0))))), (((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))), (((((d+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0))))), (((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0))))), ((((b+(a+b+t0)+(a+b+t0))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t5,_,_,c2,_,_,t⟩ |
    ⟨t5,f5,c0,c1,_,_,_,_,t⟩ |
    ⟨t5,_,_,c2,_,_,_,t⟩ |
    ⟨t5,c0,c1,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d2218 a b d g t0 w h1 h4 h2 h3 c0 h0
  · exact d2220 a b d g t0 w h0 h4 h3 c0 h1 h2
  · have hh : Valid ⟨((((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))), ((((b+(b+(a+b+t0)+(a+b+t0)))))+(((b+(b+(a+b+t0)+(a+b+t0))))+(((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))), ((((((d+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))))), ((((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))))), (((((b+(a+b+t0)+(a+b+t0)))))), .short⟩ := validOf (m := .banBoth) (n := 5) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2222 a b d g t0 w h4 h3 u4 h1 h0 h2
  · exact d2224 a b d g t0 w h2 h0 c2 h4 h3 h1
  · exact d2226 a b d g t0 t5 w h4 h0 h1 c0 h2 c1 h3
  · exact d2228 a b d g t0 w h3 h1 h2 h0 h4 c2
  · exact d2229 a b d g t0 t5 w h0 h1 h2 h3 h4 c0 c1 t
  · exact d2240 a b d g t0 w h0 h1 h2 h3 h4 t
  · exact d2277 a b d g t0 w h1 h4 h0 h2 h3 c0
  · exact d2279 a b d g t0 w h1 h3 c0 h4 h2 h0


private theorem d2215 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (a ≤ t0))
  (h2 : (a+g < w))
  (h3 : (b < (w+t0)+g))
  (h4 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (tree : Walk 7 .banBothV ⟨((b+(b+(a+b+t0)+(a+b+t0)))), (((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))), ((((d+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))), ((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))), (((b+(a+b+t0)+(a+b+t0)))), .forced⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t4,c0,c1,_,_,_,t⟩ |
    ⟨t4,c0,_,_,_,_,c5,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · exact d2216 a b d g t0 w h0 h1 h2 h3 h4 t
  · exact t
  · exact d2281 a b d g t0 t4 w c0 h0 h1 c1 h2 h4 h3
  · exact d2283 a b d g t0 t4 w h3 c5 c0 h1 h4 h0 h2
  · exact d2285 a b d g t0 w c3
  · exact d2287 a b d g t0 w c3


private theorem d2092 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (a ≤ t0))
  (h2 : (a+g < w))
  (h3 : (b < (w+t0)+g))
  (h4 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (tree : Walk 8 .banBoth ⟨((b+(a+b+t0)+(a+b+t0))), (b+(b+(a+b+t0)+(a+b+t0))), (((d+t0)+(a+b+t0))), (((w+t0)+g+(a+b+t0))), (((a+b+t0))+b), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t3,c0,c1,_,_,_,t⟩ |
    ⟨t3,f3,_,_,c2,_,_,_,t⟩ |
    ⟨t3,c0,_,_,_,_,c5,t⟩ |
    ⟨t3,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,_,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · have hh : Valid ⟨(((b+(a+b+t0)+(a+b+t0)))), (((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))), ((((d+t0)+(a+b+t0)))), ((((w+t0)+g+(a+b+t0)))), ((((a+b+t0))+b)), .long⟩ := validOf (m := .banBoth) (n := 7) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2094 a b d g t0 w h3 u4 h4 h2 h0 h1
  · have hh : Valid ⟨((b+(b+(a+b+t0)+(a+b+t0)))), (((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))), ((((d+t0)+(a+b+t0)))), ((((w+t0)+g+(a+b+t0)))), ((((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))), .long⟩ := validOf (m := .banBoth) (n := 7) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2096 a b d g t0 w h3 h4 h2 h1 h0 u4
  · exact d2098 a b d g t0 w h1 h3 c0 h2 h4 h0
  · exact d2099 a b d g t0 t3 w h0 h1 h2 h3 h4 c0 c1 t
  · exact d2208 a b d g t0 w h3 h2 h4 h1 h0 c2
  · exact d2210 a b d g t0 t3 w h1 c5 c0 h2 h0 h3 h4
  · exact d2212 a b d g t0 w c2 h3 h4 h2 h1 h0
  · have hh : Valid ⟨(((b+(a+b+t0)+(a+b+t0)))), (((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))), ((((d+t0)+(a+b+t0)))), ((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)), ((b+(b+(a+b+t0)+(a+b+t0)))), .long⟩ := validOf (m := .banBoth) (n := 7) t
    obtain ⟨_,_,_,u3,_,_,_,_⟩ := hh
    exact d2214 a b g t0 w u3 c0
  · exact d2215 a b d g t0 w h0 h1 h2 h3 h4 t
  · have hh : Valid ⟨((b+(b+(a+b+t0)+(a+b+t0)))), (((b+(a+b+t0)+(a+b+t0)))+(b+(b+(a+b+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))), ((((d+t0)+(a+b+t0)))+((b+(a+b+t0)+(a+b+t0)))), ((((w+t0)+g+(a+b+t0)))+(((a+b+t0))+b)+((b+(a+b+t0)+(a+b+t0)))), (((b+(a+b+t0)+(a+b+t0)))), .long⟩ := validOf (m := .banBothV) (n := 7) t
    obtain ⟨_,_,_,u3,_,_,_,_⟩ := hh
    exact d2289 a b g t0 w u3 c4


private theorem d1921 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (a ≤ t0))
  (h2 : (a+g < w))
  (h3 : (b < (w+t0)+g))
  (h4 : (3*(w+t0)+(a+b+t0)+g+2*(d+t0) < 2*(b+(a+b+t0)) ∨ 3*((w+t0)+(a+b+t0))+g < 2*(a+b+t0)))
  (tree : Walk 9 .banBoth ⟨b, (b+(a+b+t0)+(a+b+t0)), ((d+t0)+(a+b+t0)), ((w+t0)+g+(a+b+t0)), ((a+b+t0)), .forced⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t2,c0,c1,_,_,_,t⟩ |
    ⟨t2,c0,_,_,_,_,c5,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · exact d1922 a b d g t0 w h0 h1 h2 h3 h4 t
  · exact d2092 a b d g t0 w h0 h1 h2 h3 h4 t
  · exact d2291 a b d g t0 t2 w h2 h4 c0 h1 h3 h0 c1
  · exact d2293 a b d g t0 t2 w c0 c5 h0 h2 h1 h3 h4
  · exact d2295 a b d g t0 w c3 h0 h1 h2 h4 h3
  · exact d2297 a b d g t0 w h2 h4 h3 h0 c3 h1


private theorem d1096 (a b d g t0 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (a ≤ t0))
  (h3 : (3*w+t0+2*d < 2*(a+b) ∨ 3*(w+t0) < 2*b ∨ 3*(w+t0)+2*d < 2*(a+b+g)))
  (h4 : (a+g < w))
  (tree : Walk 10 .banBothL ⟨b, (a+b+t0), (d+t0), (w+t0), g, .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,v5,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t1,c0,_,_,_,_,c5,t⟩ |
    ⟨t1,_,_,_,_,_,t⟩ |
    ⟨c0,_,_,c3,t⟩ |
    ⟨c0,_,_,c3,c4,t⟩
  · exact d1097 a b d g t0 w h0 h1 v5 h3 h4 t
  · exact d1898 a b d g t0 w h0 h1 h4 t
  · exact d1920 a b g t0 t1 w h4 c0 h1 h0 c5
  · exact t
  · exact d1921 a b d g t0 w h0 h2 h4 c0 c3 t
  · exact d2299 a b d g t0 w h0 c0 h2 c3 c4


private theorem d2324 (a b d f2 g t2 t4 w : Nat)
  (h0 : (w < b))
  (h1 : (b < w+g))
  (h2 : (g < w))
  (h3 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : ((b+(a+b+a)) ≤ t2))
  (h6 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h7 : (a+(b+(a+b+a)) ≤ f2))
  (h8 : (f2 ≤ a+t2))
  (h9 : (b ≤ t4))
  (h10 : (3*((((w+g+a))+t2))+t4+2*((((d+a))+t2)) < 2*(b+(b+(b+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2))+t4) < 2*(b+(b+(b+(a+b+a))+t2)) ∨ 3*(((((w+g+a))+t2))+t4)+2*((((d+a))+t2)) < 2*(b+(b+(b+(b+(a+b+a))+t2))+f2)))
  (tree : Walk 6 .banBothL ⟨((b+(b+(b+(a+b+a))+t2))), (b+(b+(b+(b+(a+b+a))+t2))+t4), (((((d+a))+t2))+t4), (((((w+g+a))+t2))+t4), f2, .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t5,c0,_,_,_,_,c5,t⟩ |
    ⟨t5,_,_,_,_,_,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · have hh : Valid ⟨(((b+(b+(b+(a+b+a))+t2)))), (((b+(b+(b+(a+b+a))+t2)))+(b+(b+(b+(b+(a+b+a))+t2))+t4)), ((((((d+a))+t2))+t4)), ((((((w+g+a))+t2))+t4)), (f2+(b+(b+(b+(b+(a+b+a))+t2))+t4)), .long⟩ := validOf (m := .banBoth) (n := 5) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2326 a b d f2 g t2 t4 w h6 h10 h8 h0 u4 h5 h3 h2 h4 h1
  · have hh : Valid ⟨((b+(b+(b+(b+(a+b+a))+t2))+t4)), (((b+(b+(b+(a+b+a))+t2)))+(b+(b+(b+(b+(a+b+a))+t2))+t4)), ((((((d+a))+t2))+t4)), ((((((w+g+a))+t2))+t4)), f2, .long⟩ := validOf (m := .banBoth) (n := 5) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2328 a b d f2 g t2 t4 w h1 h3 h10 h8 h0 h5 h6 h2 u4 h4
  · exact d2330 a b f2 g t2 t4 t5 w h0 h1 h4 h8 c0 h2 c5
  · exact t
  · exact d2332 a b d f2 g t2 t4 w c3 h1 h9 h5 h4 h7
  · exact d2334 a b d f2 g t2 t4 w h9 h4 h5 h7 h1 c3


private theorem d2350 (a b d f2 g t2 t9 w : Nat)
  (h0 : (a < b))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : (g < w))
  (h4 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h5 : ((w+g+a) < (a+b+a)))
  (h6 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h7 : (f2 ≤ a+t2))
  (h8 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (h9 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h10 : (3*(((((((((w+g+a))+t2))+f2)))))+t9+2*(((((((((d+a))+t2))))))) < 2*(b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))) ∨ 3*((((((((((w+g+a))+t2))+f2)))))+t9) < 2*(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))) ∨ 3*((((((((((w+g+a))+t2))+f2)))))+t9)+2*(((((((((d+a))+t2))))))) < 2*(b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+((((((b+(b+(b+(a+b+a))+t2))))))))))
  (h11 : ((b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+t9 < (((((((((w+g+a))+t2))+f2)))))+((((((b+(b+(b+(a+b+a))+t2)))))))))
  (tree : Walk 1 .banBothL ⟨((b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))), (b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+t9), ((((((((((d+a))+t2)))))))+t9), ((((((((((w+g+a))+t2))+f2)))))+t9), (((((((b+(b+(b+(a+b+a))+t2)))))))+b+t9), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t10,_,_,_,_,c4,t⟩ |
    ⟨t10,f10,_,_,c2,_,_,_,t⟩ |
    ⟨t10,_,_,_,_,_,_,t⟩ |
    ⟨t10,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨(((b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))))), (((b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))))+(b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+t9)), (((((((((((d+a))+t2)))))))+t9)), (((((((((((w+g+a))+t2))+f2)))))+t9)), ((((((((b+(b+(b+(a+b+a))+t2)))))))+b+t9)), .long⟩ := validOf (m := .banBoth) (n := 0) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2352 a b d f2 g t2 t9 w h3 h5 h0 h10 h2 h4 h8 h11 u4
  · have hh : Valid ⟨((b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+t9)), (((b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))))+(b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+t9)), (((((((((((d+a))+t2)))))))+t9)), (((((((((((w+g+a))+t2))+f2)))))+t9)), ((((((((b+(b+(b+(a+b+a))+t2)))))))+b+t9)+((b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))))), .long⟩ := validOf (m := .banBoth) (n := 0) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2354 a b d f2 g t2 t9 w h0 h3 h8 h10 h2 h4 h11 h5 u4
  · exact d2356 a b f2 g t2 t9 w h2 h1 c0 h5 h7 h3
  · exact d2358 a b d f2 g t2 t9 w h3 h4 h8 h2 h9 h6 h5 h11 h0 c4
  · exact d2360 a b f2 g t2 t9 w c2 h7 h5 h1 h2 h3
  · exact t
  · exact t
  · exact d2362 a b f2 g t2 t9 w h3 h2 h1 c0 h7 h5
  · exact d2364 a b f2 g t2 t9 w c1 h9
  · exact d2366 a b f2 g t2 t9 w c1 h9


private theorem d2339 (a b d f2 g t2 w : Nat)
  (h0 : (a < b))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : (g < w))
  (h4 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h5 : ((w+g+a) < (a+b+a)))
  (h6 : ((b+(a+b+a)) ≤ t2))
  (h7 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h8 : (a+(b+(a+b+a)) ≤ f2))
  (h9 : (f2 ≤ a+t2))
  (h10 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (h11 : (3*((((w+g+a))+t2))+f2+2*((((d+a))+t2)) < 2*(b+(b+(b+(b+(a+b+a))+t2))) ∨ 3*((((w+g+a))+t2))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (h12 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (tree : Walk 2 .banBoth ⟨b, (b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))), (((((((((d+a))+t2))))))), (((((((((w+g+a))+t2))+f2))))), ((((((b+(b+(b+(a+b+a))+t2))))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t9,c0,c1,_,_,_,t⟩ |
    ⟨t9,f9,_,_,c2,_,_,_,t⟩ |
    ⟨t9,_,c1,_,_,_,c5,t⟩ |
    ⟨t9,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · have hh : Valid ⟨b, (b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))), ((((((((((d+a))+t2)))))))), ((((((((((w+g+a))+t2))+f2)))))), (((((((b+(b+(b+(a+b+a))+t2)))))))), .long⟩ := validOf (m := .banBoth) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2341 a b d f2 g t2 w h11 h5 h8 h6 h1 h2 h3 u4
  · have hh : Valid ⟨((b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))), (b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))), ((((((((((d+a))+t2)))))))), ((((((((((w+g+a))+t2))+f2)))))), (((((((b+(b+(b+(a+b+a))+t2)))))))+b), .long⟩ := validOf (m := .banBoth) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2343 a b d f2 g t2 w h1 h6 u4 h11 h5 h3 h8 h2
  · exact d2345 a b f2 g t2 w c0 h12
  · exact d2347 a b d f2 g t2 t9 w c0 h8 h3 h2 h5 c1 h6 h1
  · exact d2349 a b f2 g t2 w h12 c2
  · exact d2350 a b d f2 g t2 t9 w h0 h1 h2 h3 h4 h5 h7 h9 h10 h12 c1 c5 t
  · exact d2368 a b f2 g t2 w h12 c2
  · exact d2370 a b f2 g t2 w c0 h12
  · have hh : Valid ⟨((b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))), (b+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+b), ((((((((((d+a))+t2)))))))+b), ((((((((((w+g+a))+t2))+f2)))))+((((((b+(b+(b+(a+b+a))+t2)))))))+b), b, .forced⟩ := validOf (m := .banBothV) (n := 1) t
    obtain ⟨_,_,_,u3,_,_,_,_⟩ := hh
    exact d2372 a b f2 g t2 w c1 h2 u3 h6 h5
  · exact d2374 a b f2 g t2 w c4 h12


private theorem d2375 (a b d f2 g t2 w : Nat)
  (h0 : (a < b))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : (g < w))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : (f2 ≤ a+t2))
  (h6 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (h7 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (tree : Walk 2 .banBoth ⟨((b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))), (b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))), (((((((((d+a))+t2))))))), (((((((((w+g+a))+t2))+f2))))), ((((((b+(b+(b+(a+b+a))+t2))))))+b), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t9,_,_,_,_,c4,t⟩ |
    ⟨t9,f9,_,_,c2,_,_,_,t⟩ |
    ⟨t9,_,_,_,_,c4,_,t⟩ |
    ⟨t9,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d2377 a b f2 g t2 w h1 c2 h6 h0 h7 h2 h3
  · exact d2379 a b f2 g t2 w h1 h7 h3 c2 h0 h2 h6
  · exact d2381 a b f2 g t2 w c0 h1 h3 h4 h5 h2
  · exact d2383 a b f2 g t2 w h0 h1 h6 h3 c4 h2 h7
  · exact d2385 a b f2 g t2 w h2 h5 c2 h3 h1 h4
  · exact d2387 a b f2 g t2 w h3 h2 h7 h6 c4 h0 h1
  · exact d2389 a b f2 g t2 w h2 h5 c2 h4 h1 h3
  · exact d2391 a b f2 g t2 w c0 h1 h5 h4 h2 h3
  · exact d2393 a b f2 g t2 w h7 c1
  · exact d2395 a b f2 g t2 w c1 h7


private theorem d2402 (a b d f2 g t2 t8 w : Nat)
  (h0 : (a < b))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : (g < w))
  (h4 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h5 : ((w+g+a) < (a+b+a)))
  (h6 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h7 : (f2 ≤ a+t2))
  (h8 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (h9 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h10 : (3*((((((((w+g+a))+t2))+f2))))+t8+2*((((((((d+a))+t2)))))) < 2*(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))) ∨ 3*(((((((((w+g+a))+t2))+f2))))+t8) < 2*(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))) ∨ 3*(((((((((w+g+a))+t2))+f2))))+t8)+2*((((((((d+a))+t2)))))) < 2*(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+(((((b+(b+(b+(a+b+a))+t2)))))))))
  (h11 : ((b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+t8 < ((((((((w+g+a))+t2))+f2))))+(((((b+(b+(b+(a+b+a))+t2))))))))
  (tree : Walk 2 .banBothL ⟨((b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))), (b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+t8), (((((((((d+a))+t2))))))+t8), (((((((((w+g+a))+t2))+f2))))+t8), ((((((b+(b+(b+(a+b+a))+t2))))))+b+t8), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t9,_,_,_,_,c4,t⟩ |
    ⟨t9,f9,_,_,c2,_,_,_,t⟩ |
    ⟨t9,_,_,_,_,_,_,t⟩ |
    ⟨t9,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨(((b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))), (((b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+t8)), ((((((((((d+a))+t2))))))+t8)), ((((((((((w+g+a))+t2))+f2))))+t8)), (((((((b+(b+(b+(a+b+a))+t2))))))+b+t8)), .long⟩ := validOf (m := .banBoth) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2404 a b d f2 g t2 t8 w h2 h10 h5 h3 h8 h4 h0 h11 u4
  · have hh : Valid ⟨((b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+t8)), (((b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))+(b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+t8)), ((((((((((d+a))+t2))))))+t8)), ((((((((((w+g+a))+t2))+f2))))+t8)), (((((((b+(b+(b+(a+b+a))+t2))))))+b+t8)+((b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))))), .long⟩ := validOf (m := .banBoth) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2406 a b d f2 g t2 t8 w h2 h5 h10 u4 h8 h3 h11 h0 h4
  · exact d2408 a b f2 g t2 t8 w h1 h7 h3 h5 c0 h2
  · exact d2410 a b d f2 g t2 t8 w h11 h8 h6 h9 h2 h4 h5 h3 h0 c4
  · exact d2412 a b f2 g t2 t8 w h1 h2 c2 h7 h3 h5
  · exact t
  · exact t
  · exact d2414 a b f2 g t2 t8 w h7 h1 h3 h5 c0 h2
  · exact d2416 a b f2 g t2 t8 w c1 h9
  · exact d2418 a b f2 g t2 t8 w h9 c1


private theorem d2338 (a b d f2 g t2 w : Nat)
  (h0 : (a < b))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : (g < w))
  (h4 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h5 : ((w+g+a) < (a+b+a)))
  (h6 : ((b+(a+b+a)) ≤ t2))
  (h7 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h8 : (a+(b+(a+b+a)) ≤ f2))
  (h9 : (f2 ≤ a+t2))
  (h10 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (h11 : (3*((((w+g+a))+t2))+f2+2*((((d+a))+t2)) < 2*(b+(b+(b+(b+(a+b+a))+t2))) ∨ 3*((((w+g+a))+t2))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (h12 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (tree : Walk 3 .banBoth ⟨b, (b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))), ((((((((d+a))+t2)))))), ((((((((w+g+a))+t2))+f2)))), (((((b+(b+(b+(a+b+a))+t2)))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t8,c0,c1,_,_,_,t⟩ |
    ⟨t8,f8,_,_,c2,_,_,_,t⟩ |
    ⟨t8,_,c1,_,_,_,c5,t⟩ |
    ⟨t8,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,_,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · exact d2339 a b d f2 g t2 w h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 t
  · exact d2375 a b d f2 g t2 w h0 h1 h2 h3 h5 h9 h10 h12 t
  · exact d2397 a b f2 g t2 w h12 c0
  · exact d2399 a b d f2 g t2 t8 w h3 h6 h1 h5 c1 h8 h2 c0
  · exact d2401 a b f2 g t2 w c2 h12
  · exact d2402 a b d f2 g t2 t8 w h0 h1 h2 h3 h4 h5 h7 h9 h10 h12 c1 c5 t
  · exact d2420 a b f2 g t2 w c2 h12
  · exact d2422 a b f2 g t2 w h12 c0
  · have hh : Valid ⟨((b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))), (b+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+b), (((((((((d+a))+t2))))))+b), (((((((((w+g+a))+t2))+f2))))+(((((b+(b+(b+(a+b+a))+t2))))))+b), b, .forced⟩ := validOf (m := .banBothV) (n := 2) t
    obtain ⟨_,_,_,u3,_,_,_,_⟩ := hh
    exact d2424 a b f2 g t2 w h6 h8 u3 h5 h2
  · exact d2426 a b f2 g t2 w h12 c4


private theorem d2427 (a b d f2 g t2 w : Nat)
  (h0 : (a < b))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : (g < w))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : (f2 ≤ a+t2))
  (h6 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (h7 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (tree : Walk 3 .banBoth ⟨((b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))), (b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))), ((((((((d+a))+t2)))))), ((((((((w+g+a))+t2))+f2)))), (((((b+(b+(b+(a+b+a))+t2)))))+b), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t8,_,_,_,_,c4,t⟩ |
    ⟨t8,f8,_,_,c2,_,_,_,t⟩ |
    ⟨t8,_,_,_,_,c4,_,t⟩ |
    ⟨t8,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d2429 a b f2 g t2 w c2 h6 h3 h7 h1 h0 h2
  · exact d2431 a b f2 g t2 w h2 h0 h1 c2 h3 h6 h7
  · exact d2433 a b f2 g t2 w h3 h4 h5 h1 h2 c0
  · exact d2435 a b f2 g t2 w c4 h7 h3 h1 h2 h0 h6
  · exact d2437 a b f2 g t2 w h3 h4 c2 h1 h2 h5
  · exact d2439 a b f2 g t2 w h2 h3 h1 c4 h7 h6 h0
  · exact d2441 a b f2 g t2 w h4 h3 h5 h2 h1 c2
  · exact d2443 a b f2 g t2 w h2 h3 c0 h4 h5 h1
  · exact d2445 a b f2 g t2 w h7 c1
  · exact d2447 a b f2 g t2 w h7 c1


private theorem d2454 (a b d f2 g t2 t7 w : Nat)
  (h0 : (a < b))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : (g < w))
  (h4 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h5 : ((w+g+a) < (a+b+a)))
  (h6 : ((b+(a+b+a)) ≤ t2))
  (h7 : (a+(b+(a+b+a)) ≤ f2))
  (h8 : (f2 ≤ a+t2))
  (h9 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (h10 : (3*((((w+g+a))+t2))+f2+2*((((d+a))+t2)) < 2*(b+(b+(b+(b+(a+b+a))+t2))) ∨ 3*((((w+g+a))+t2))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (h11 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h12 : ((b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))+t7 < (((((((w+g+a))+t2))+f2)))+((((b+(b+(b+(a+b+a))+t2)))))))
  (tree : Walk 3 .banBothL ⟨((b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))), (b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))+t7), ((((((((d+a))+t2)))))+t7), ((((((((w+g+a))+t2))+f2)))+t7), (((((b+(b+(b+(a+b+a))+t2)))))+b+t7), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t8,c0,c1,_,_,c4,t⟩ |
    ⟨t8,f8,_,_,c2,_,_,_,t⟩ |
    ⟨t8,_,_,_,_,_,_,t⟩ |
    ⟨t8,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨(((b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))), (((b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))+t7)), (((((((((d+a))+t2)))))+t7)), (((((((((w+g+a))+t2))+f2)))+t7)), ((((((b+(b+(b+(a+b+a))+t2)))))+b+t7)), .long⟩ := validOf (m := .banBoth) (n := 2) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2456 a b d f2 g t2 t7 w h3 h12 h7 h0 h4 h2 h6 h10 h5 u4
  · have hh : Valid ⟨((b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))+t7)), (((b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))+(b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))+t7)), (((((((((d+a))+t2)))))+t7)), (((((((((w+g+a))+t2))+f2)))+t7)), ((((((b+(b+(b+(a+b+a))+t2)))))+b+t7)+((b+(b+(b+(b+(b+(b+(a+b+a))+t2))))))), .long⟩ := validOf (m := .banBoth) (n := 2) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2458 a b d f2 g t2 t7 w h5 h3 h7 h2 u4 h4 h10 h12 h0 h6
  · exact d2460 a b f2 g t2 t7 w h8 h2 h5 h3 h1 c0
  · exact d2462 a b d f2 g t2 t7 t8 w h9 h5 h6 h4 c0 h0 h3 h11 h2 c1 c4
  · exact d2464 a b f2 g t2 t7 w h5 h3 h2 c2 h8 h1
  · exact t
  · exact t
  · exact d2466 a b f2 g t2 t7 w h2 h8 h1 h5 h3 c0
  · exact d2468 a b f2 g t2 t7 w h11 c1
  · exact d2470 a b f2 g t2 t7 w h11 c1


private theorem d2337 (a b d f2 g t2 w : Nat)
  (h0 : (a < b))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : (g < w))
  (h4 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h5 : ((w+g+a) < (a+b+a)))
  (h6 : ((b+(a+b+a)) ≤ t2))
  (h7 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h8 : (a+(b+(a+b+a)) ≤ f2))
  (h9 : (f2 ≤ a+t2))
  (h10 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (h11 : (3*((((w+g+a))+t2))+f2+2*((((d+a))+t2)) < 2*(b+(b+(b+(b+(a+b+a))+t2))) ∨ 3*((((w+g+a))+t2))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (h12 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (tree : Walk 4 .banBoth ⟨b, (b+(b+(b+(b+(b+(b+(a+b+a))+t2))))), (((((((d+a))+t2))))), (((((((w+g+a))+t2))+f2))), ((((b+(b+(b+(a+b+a))+t2))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t7,c0,c1,_,_,_,t⟩ |
    ⟨t7,f7,_,_,c2,_,_,_,t⟩ |
    ⟨t7,_,_,_,_,_,c5,t⟩ |
    ⟨t7,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,_,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · exact d2338 a b d f2 g t2 w h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 t
  · exact d2427 a b d f2 g t2 w h0 h1 h2 h3 h5 h9 h10 h12 t
  · exact d2449 a b f2 g t2 w c0 h12
  · exact d2451 a b d f2 g t2 t7 w h6 h2 h5 c0 c1 h1 h8 h3
  · exact d2453 a b f2 g t2 w c2 h12
  · exact d2454 a b d f2 g t2 t7 w h0 h1 h2 h3 h4 h5 h6 h8 h9 h10 h11 h12 c5 t
  · exact d2472 a b f2 g t2 w c2 h12
  · exact d2474 a b f2 g t2 w c0 h12
  · have hh : Valid ⟨((b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))), (b+(b+(b+(b+(b+(b+(b+(a+b+a))+t2)))))+b), ((((((((d+a))+t2)))))+b), ((((((((w+g+a))+t2))+f2)))+((((b+(b+(b+(a+b+a))+t2)))))+b), b, .forced⟩ := validOf (m := .banBothV) (n := 3) t
    obtain ⟨_,_,_,u3,_,_,_,_⟩ := hh
    exact d2476 a b f2 g t2 w h8 h2 h6 h3 u3 h1 h5
  · exact d2478 a b f2 g t2 w c4 h12


private theorem d2479 (a b d f2 g t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (a < b))
  (h2 : (w < b))
  (h3 : (b < w+g))
  (h4 : (g < w))
  (h5 : ((w+g+a) < (a+b+a)))
  (h6 : (f2 ≤ a+t2))
  (h7 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (h8 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (tree : Walk 4 .banBoth ⟨((b+(b+(b+(b+(b+(a+b+a))+t2))))), (b+(b+(b+(b+(b+(b+(a+b+a))+t2))))), (((((((d+a))+t2))))), (((((((w+g+a))+t2))+f2))), ((((b+(b+(b+(a+b+a))+t2))))+b), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t7,_,_,_,_,c4,t⟩ |
    ⟨t7,f7,_,_,c2,_,_,_,t⟩ |
    ⟨t7,_,_,_,_,c4,_,t⟩ |
    ⟨t7,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d2481 a b f2 g t2 w h7 h8 h1 c2 h3 h2 h4
  · exact d2483 a b f2 g t2 w c2 h4 h1 h7 h8 h2 h3
  · exact d2485 a b f2 g t2 w h5 h3 c0 h4 h2 h6
  · exact d2487 a b f2 g t2 w h7 c4 h8 h3 h1 h2 h4
  · exact d2489 a b f2 g t2 w h6 h4 h2 h3 h5 c2
  · exact d2491 a b f2 g t2 w h1 c4 h7 h4 h3 h8 h2
  · exact d2493 a b f2 g t2 w h5 h6 h3 h2 h4 c2
  · exact d2495 a b f2 g t2 w h4 h6 h0 h3 c0 h2
  · exact d2497 a b f2 g t2 w c1 h8
  · exact d2499 a b f2 g t2 w h8 c1


private theorem d2506 (a b d f2 g t2 t6 w : Nat)
  (h0 : (0 < a))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : (g < w))
  (h4 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h5 : ((w+g+a) < (a+b+a)))
  (h6 : ((b+(a+b+a)) ≤ t2))
  (h7 : (a+(b+(a+b+a)) ≤ f2))
  (h8 : (f2 ≤ a+t2))
  (h9 : (3*((((w+g+a))+t2))+f2+2*((((d+a))+t2)) < 2*(b+(b+(b+(b+(a+b+a))+t2))) ∨ 3*((((w+g+a))+t2))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (h10 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h11 : (3*((((((w+g+a))+t2))+f2))+t6+2*((((((d+a))+t2)))) < 2*(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))) ∨ 3*(((((((w+g+a))+t2))+f2))+t6) < 2*(b+(b+(b+(b+(b+(a+b+a))+t2)))) ∨ 3*(((((((w+g+a))+t2))+f2))+t6)+2*((((((d+a))+t2)))) < 2*(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))))))
  (h12 : ((b+(b+(b+(b+(b+(a+b+a))+t2))))+t6 < ((((((w+g+a))+t2))+f2))+(((b+(b+(b+(a+b+a))+t2))))))
  (tree : Walk 4 .banBothL ⟨((b+(b+(b+(b+(b+(a+b+a))+t2))))), (b+(b+(b+(b+(b+(b+(a+b+a))+t2))))+t6), (((((((d+a))+t2))))+t6), (((((((w+g+a))+t2))+f2))+t6), ((((b+(b+(b+(a+b+a))+t2))))+b+t6), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t7,_,_,_,_,c4,t⟩ |
    ⟨t7,f7,_,_,c2,_,_,_,t⟩ |
    ⟨t7,_,_,_,_,_,_,t⟩ |
    ⟨t7,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨(((b+(b+(b+(b+(b+(a+b+a))+t2)))))), (((b+(b+(b+(b+(b+(a+b+a))+t2)))))+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))+t6)), ((((((((d+a))+t2))))+t6)), ((((((((w+g+a))+t2))+f2))+t6)), (((((b+(b+(b+(a+b+a))+t2))))+b+t6)), .long⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2508 a b d f2 g t2 t6 w h3 h12 h2 h9 h4 h6 h7 h1 h5 u4
  · have hh : Valid ⟨((b+(b+(b+(b+(b+(b+(a+b+a))+t2))))+t6)), (((b+(b+(b+(b+(b+(a+b+a))+t2)))))+(b+(b+(b+(b+(b+(b+(a+b+a))+t2))))+t6)), ((((((((d+a))+t2))))+t6)), ((((((((w+g+a))+t2))+f2))+t6)), (((((b+(b+(b+(a+b+a))+t2))))+b+t6)+((b+(b+(b+(b+(b+(a+b+a))+t2)))))), .long⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2510 a b d f2 g t2 t6 w h12 h1 h4 h2 h6 u4 h5 h9 h7 h3
  · exact d2512 a b f2 g t2 t6 w c0 h3 h1 h8 h2 h5
  · exact d2514 a b d f2 g t2 t6 w h11 h6 h7 h10 h1 h3 h2 h5 c4
  · exact d2516 a b f2 g t2 t6 w h1 h5 h8 c2 h2 h3
  · exact t
  · exact t
  · exact d2518 a b f2 g t2 t6 w h1 h2 h3 h0 h8 c0
  · exact d2520 a b f2 g t2 t6 w c1 h10
  · exact d2522 a b f2 g t2 t6 w c1 h10


private theorem d2336 (a b d f2 g t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (a < b))
  (h2 : (w < b))
  (h3 : (b < w+g))
  (h4 : (g < w))
  (h5 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h6 : ((w+g+a) < (a+b+a)))
  (h7 : ((b+(a+b+a)) ≤ t2))
  (h8 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h9 : (a+(b+(a+b+a)) ≤ f2))
  (h10 : (f2 ≤ a+t2))
  (h11 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (h12 : (3*((((w+g+a))+t2))+f2+2*((((d+a))+t2)) < 2*(b+(b+(b+(b+(a+b+a))+t2))) ∨ 3*((((w+g+a))+t2))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (h13 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (tree : Walk 5 .banBoth ⟨b, (b+(b+(b+(b+(b+(a+b+a))+t2)))), ((((((d+a))+t2)))), ((((((w+g+a))+t2))+f2)), (((b+(b+(b+(a+b+a))+t2)))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t6,c0,c1,_,_,_,t⟩ |
    ⟨t6,f6,_,_,c2,_,_,_,t⟩ |
    ⟨t6,_,c1,_,_,_,c5,t⟩ |
    ⟨t6,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,_,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · exact d2337 a b d f2 g t2 w h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 t
  · exact d2479 a b d f2 g t2 w h0 h1 h2 h3 h4 h6 h10 h11 h13 t
  · exact d2501 a b f2 g t2 w h13 c0
  · exact d2503 a b d f2 g t2 t6 w h2 h6 c0 h3 h7 h4 h9 c1
  · exact d2505 a b f2 g t2 w h13 c2
  · exact d2506 a b d f2 g t2 t6 w h0 h2 h3 h4 h5 h6 h7 h9 h10 h12 h13 c1 c5 t
  · exact d2524 a b f2 g t2 w h13 c2
  · exact d2526 a b f2 g t2 w h13 c0
  · have hh : Valid ⟨((b+(b+(b+(b+(b+(a+b+a))+t2))))), (b+(b+(b+(b+(b+(b+(a+b+a))+t2))))+b), (((((((d+a))+t2))))+b), (((((((w+g+a))+t2))+f2))+(((b+(b+(b+(a+b+a))+t2))))+b), b, .forced⟩ := validOf (m := .banBothV) (n := 4) t
    obtain ⟨_,_,_,u3,_,_,_,_⟩ := hh
    exact d2528 a b f2 g t2 w h6 u3 h7 h3 h9 h4 h2
  · exact d2530 a b f2 g t2 w c4 h13


private theorem d2531 (a b d f2 g t2 w : Nat)
  (h0 : (w < b))
  (h1 : (b < w+g))
  (h2 : (g < w))
  (h3 : ((w+g+a) < (a+b+a)))
  (h4 : (f2 ≤ a+t2))
  (h5 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (tree : Walk 5 .banBoth ⟨((b+(b+(b+(b+(a+b+a))+t2)))), (b+(b+(b+(b+(b+(a+b+a))+t2)))), ((((((d+a))+t2)))), ((((((w+g+a))+t2))+f2)), (((b+(b+(b+(a+b+a))+t2)))+b), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t6,_,_,_,_,c4,t⟩ |
    ⟨t6,f6,_,_,c2,_,_,_,t⟩ |
    ⟨t6,_,_,_,_,c4,_,t⟩ |
    ⟨t6,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d2533 a b f2 g t2 w v3 c2 h5
  · exact d2535 a b f2 g t2 w h5 v3 c2
  · exact d2537 a b f2 g t2 w h1 h0 h2 c0 h3 h4
  · exact d2539 a b f2 g t2 w h5 v3 c4
  · exact d2541 a b f2 g t2 w c2 h3 h1 h4 h0 h2
  · exact d2543 a b f2 g t2 w h5 c4 v3
  · exact d2545 a b f2 g t2 w h1 h3 h2 c2 h0 h4
  · exact d2547 a b f2 g t2 w h3 h4 c0 h0 h2 h1
  · exact d2549 a b f2 g t2 w c1 h5
  · exact d2551 a b f2 g t2 w c1 h5


private theorem d2558 (a b d f2 g t2 t5 w : Nat)
  (h0 : (w < b))
  (h1 : (b < w+g))
  (h2 : (g < w))
  (h3 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : ((b+(a+b+a)) ≤ t2))
  (h6 : (a+(b+(a+b+a)) ≤ f2))
  (h7 : (f2 ≤ a+t2))
  (h8 : (3*((((w+g+a))+t2))+f2+2*((((d+a))+t2)) < 2*(b+(b+(b+(b+(a+b+a))+t2))) ∨ 3*((((w+g+a))+t2))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (h9 : ((((((w+g+a))+t2))+f2) < (b+(b+(b+(b+(a+b+a))+t2)))))
  (h10 : (3*(((((w+g+a))+t2))+f2)+t5+2*(((((d+a))+t2))) < 2*(b+(b+(b+(b+(b+(a+b+a))+t2)))) ∨ 3*((((((w+g+a))+t2))+f2)+t5) < 2*(b+(b+(b+(b+(a+b+a))+t2))) ∨ 3*((((((w+g+a))+t2))+f2)+t5)+2*(((((d+a))+t2))) < 2*(b+(b+(b+(b+(b+(a+b+a))+t2)))+((b+(b+(b+(a+b+a))+t2))))))
  (tree : Walk 5 .banBothL ⟨((b+(b+(b+(b+(a+b+a))+t2)))), (b+(b+(b+(b+(b+(a+b+a))+t2)))+t5), ((((((d+a))+t2)))+t5), ((((((w+g+a))+t2))+f2)+t5), (((b+(b+(b+(a+b+a))+t2)))+b+t5), .long⟩) : False := by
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
  · have hh : Valid ⟨(((b+(b+(b+(b+(a+b+a))+t2))))), (((b+(b+(b+(b+(a+b+a))+t2))))+(b+(b+(b+(b+(b+(a+b+a))+t2)))+t5)), (((((((d+a))+t2)))+t5)), (((((((w+g+a))+t2))+f2)+t5)), ((((b+(b+(b+(a+b+a))+t2)))+b+t5)), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2560 a b d f2 g t2 t5 w h4 h5 h1 h6 h3 h8 h0 h10 h2 u4
  · have hh : Valid ⟨((b+(b+(b+(b+(b+(a+b+a))+t2)))+t5)), (((b+(b+(b+(b+(a+b+a))+t2))))+(b+(b+(b+(b+(b+(a+b+a))+t2)))+t5)), (((((((d+a))+t2)))+t5)), (((((((w+g+a))+t2))+f2)+t5)), ((((b+(b+(b+(a+b+a))+t2)))+b+t5)+((b+(b+(b+(b+(a+b+a))+t2))))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2562 a b d f2 g t2 t5 w u4 h4 h2 h0 h3 h5 h6 h8 h10 h1
  · exact d2564 a b f2 g t2 t5 w h0 c0 h4 h7 h2 h1
  · exact d2566 a b d f2 g t2 t5 w h10 h5 h6 h2 h9 h4 h0 h1 c4
  · exact d2568 a b f2 g t2 t5 w h2 c2 h0 h4 h7 h1
  · exact t
  · exact t
  · exact d2570 a b f2 g t2 t5 w h7 c0 h0 h2 h4 h1
  · exact d2572 a b f2 g t2 t5 w h9 c1
  · exact d2574 a b f2 g t2 t5 w h9 c1


private theorem d2335 (a b d f2 g t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (a < b))
  (h2 : (w < b))
  (h3 : (b < w+g))
  (h4 : (g < w))
  (h5 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h6 : ((w+g+a) < (a+b+a)))
  (h7 : ((b+(a+b+a)) ≤ t2))
  (h8 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h9 : (a+(b+(a+b+a)) ≤ f2))
  (h10 : (f2 ≤ a+t2))
  (h11 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (h12 : (3*((((w+g+a))+t2))+f2+2*((((d+a))+t2)) < 2*(b+(b+(b+(b+(a+b+a))+t2))) ∨ 3*((((w+g+a))+t2))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (tree : Walk 6 .banBoth ⟨b, (b+(b+(b+(b+(a+b+a))+t2))), (((((d+a))+t2))), (((((w+g+a))+t2))+f2), ((b+(b+(b+(a+b+a))+t2))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t5,c0,c1,_,_,_,t⟩ |
    ⟨t5,f5,_,_,c2,_,_,_,t⟩ |
    ⟨t5,_,c1,_,_,_,_,t⟩ |
    ⟨t5,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,_,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · exact d2336 a b d f2 g t2 w h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 v3 t
  · exact d2531 a b d f2 g t2 w h2 h3 h4 h6 h10 v3 t
  · exact d2553 a b f2 g t2 w v3 c0
  · exact d2555 a b d f2 g t2 t5 w h2 h9 h3 h7 c0 h4 h6 c1
  · exact d2557 a b f2 g t2 w c2 v3
  · exact d2558 a b d f2 g t2 t5 w h2 h3 h4 h5 h6 h7 h9 h10 h12 v3 c1 t
  · exact d2576 a b f2 g t2 w c2 v3
  · exact d2578 a b f2 g t2 w v3 c0
  · have hh : Valid ⟨((b+(b+(b+(b+(a+b+a))+t2)))), (b+(b+(b+(b+(b+(a+b+a))+t2)))+b), ((((((d+a))+t2)))+b), ((((((w+g+a))+t2))+f2)+((b+(b+(b+(a+b+a))+t2)))+b), b, .forced⟩ := validOf (m := .banBothV) (n := 5) t
    obtain ⟨_,_,_,u3,_,_,_,_⟩ := hh
    exact d2580 a b f2 g t2 w h6 h2 h7 u3 h3 h4 h9
  · exact d2582 a b f2 g t2 w v3 c4


private theorem d2311 (a b d f2 g t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (a < b))
  (h2 : (w < b))
  (h3 : (b < w+g))
  (h4 : (g < w))
  (h5 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h6 : ((w+g+a) < (a+b+a)))
  (h7 : ((b+(a+b+a)) ≤ t2))
  (h8 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h9 : (a+(b+(a+b+a)) ≤ f2))
  (h10 : (f2 ≤ a+t2))
  (h11 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (tree : Walk 7 .banBoth ⟨b, (b+(b+(b+(a+b+a))+t2)), ((((d+a))+t2)), ((((w+g+a))+t2)), f2, .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t4,_,_,c2,_,_,t⟩ |
    ⟨t4,f4,c0,c1,_,_,_,_,t⟩ |
    ⟨t4,c0,_,_,_,_,c5,t⟩ |
    ⟨t4,c0,c1,_,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · exact d2313 a b d f2 g t2 w h6 h7 h4 h2 h5 c0 h10 h8 h3
  · exact d2315 a b d f2 g t2 w h5 h3 h10 h6 h4 h7 c0 h2 h8
  · have hh : Valid ⟨((b+(b+(b+(a+b+a))+t2))), (b+(b+(b+(b+(a+b+a))+t2))), (((((d+a))+t2))), (((((w+g+a))+t2))), f2, .short⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2317 a b d g t2 w h5 h3 h8 h2 h7 h6 h4 u4
  · exact d2319 a b d f2 g t2 w c2 h4 h2 h10 h5 h3 h6 h7 h8
  · exact d2321 a b d f2 g t2 t4 w h10 h4 c1 h8 h6 c0 h7 h2 h5 h3
  · exact d2323 a b d f2 g t2 t4 w h4 h11 c5 c0 h8 h10 h2 h1
  · exact d2324 a b d f2 g t2 t4 w h2 h3 h4 h5 h6 h7 h8 h9 h10 c0 c1 t
  · exact d2335 a b d f2 g t2 w h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 c2 t
  · exact d2584 a b d f2 g t2 w h3 h7 h4 h6 h2 h9 c3
  · exact d2586 a b d f2 g t2 w h4 h7 h3 c3 h9 h6 h2


private theorem d2620 (a b d f2 g t2 t4 t6 w : Nat)
  (h0 : (w < b))
  (h1 : (b < w+g))
  (h2 : (g < w))
  (h3 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : ((b+(a+b+a)) ≤ t2))
  (h6 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h7 : (f2 ≤ a+t2))
  (h8 : ((b+(b+(b+(a+b+a))+t2)) ≤ t4))
  (h9 : (((((((w+g+a))+t2))+t4)+((f2+b))) < ((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))))
  (h10 : (3*((((((w+g+a))+t2))+t4)+((f2+b)))+t6+2*((((((d+a))+t2))+t4)) < 2*(((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))) ∨ 3*(((((((w+g+a))+t2))+t4)+((f2+b)))+t6) < 2*((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4)) ∨ 3*(((((((w+g+a))+t2))+t4)+((f2+b)))+t6)+2*((((((d+a))+t2))+t4)) < 2*(((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4)))))
  (h11 : (((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))+t6 < ((((((w+g+a))+t2))+t4)+((f2+b)))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))))
  (tree : Walk 4 .banBothL ⟨(((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))), (((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))+t6), (((((((d+a))+t2))+t4))+t6), (((((((w+g+a))+t2))+t4)+((f2+b)))+t6), (((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))+((((b+(b+(a+b+a))+t2))))+t6), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t7,_,_,_,_,c4,t⟩ |
    ⟨t7,f7,_,_,c2,_,_,_,t⟩ |
    ⟨t7,_,_,_,_,_,_,t⟩ |
    ⟨t7,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4)))), ((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4)))+(((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))+t6)), ((((((((d+a))+t2))+t4))+t6)), ((((((((w+g+a))+t2))+t4)+((f2+b)))+t6)), ((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))+((((b+(b+(a+b+a))+t2))))+t6)), .long⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2622 a b d f2 g t2 t4 t6 w h6 h5 h7 h10 h0 h3 h4 h1 h2 h11 u4
  · have hh : Valid ⟨((((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))+t6)), ((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4)))+(((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))+t6)), ((((((((d+a))+t2))+t4))+t6)), ((((((((w+g+a))+t2))+t4)+((f2+b)))+t6)), ((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))+((((b+(b+(a+b+a))+t2))))+t6)+(((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4)))), .long⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2624 a b d f2 g t2 t4 t6 w h10 h3 u4 h0 h1 h5 h7 h4 h6 h11 h2
  · exact d2626 a b f2 g t2 t4 t6 w h4 c0 h7 h2 h8 h1 h0 h5
  · exact d2628 a b d f2 g t2 t4 t6 w h10 h5 h9 h0 h4 h6 h1 h3 h7 h2 h11 c4
  · exact d2630 a b f2 g t2 t4 t6 w h5 h0 h7 h4 h8 h1 c2 h2
  · exact t
  · exact t
  · exact d2632 a b f2 g t2 t4 t6 w h8 h5 h0 h2 h1 h4 h7 c0
  · exact d2634 a b f2 g t2 t4 t6 w c1 h9
  · exact d2636 a b f2 g t2 t4 t6 w c1 h9


private theorem d2609 (a b d f2 g t2 t4 w : Nat)
  (h0 : (w < b))
  (h1 : (b < w+g))
  (h2 : (g < w))
  (h3 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : ((b+(a+b+a)) ≤ t2))
  (h6 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h7 : (a+(b+(a+b+a)) ≤ f2))
  (h8 : (f2 ≤ a+t2))
  (h9 : ((b+(b+(b+(a+b+a))+t2)) ≤ t4))
  (h10 : (3*((((w+g+a))+t2))+t4+2*((((d+a))+t2)) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2))+t4) < 2*(b+(b+(b+(a+b+a))+t2)) ∨ 3*(((((w+g+a))+t2))+t4)+2*((((d+a))+t2)) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(f2+b))))
  (tree : Walk 5 .banBoth ⟨((((b+(b+(a+b+a))+t2)))), ((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4)), ((((((d+a))+t2))+t4)), ((((((w+g+a))+t2))+t4)+((f2+b))), ((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4)), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t6,c0,c1,_,_,_,t⟩ |
    ⟨t6,f6,_,_,c2,_,_,_,t⟩ |
    ⟨t6,_,c1,_,_,_,c5,t⟩ |
    ⟨t6,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · have hh : Valid ⟨(((((b+(b+(a+b+a))+t2))))), (((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))), (((((((d+a))+t2))+t4))), (((((((w+g+a))+t2))+t4)+((f2+b)))), (((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2611 a b d f2 g t2 t4 w h3 h1 h0 h2 h4 h10 h8 h6 h5 u4
  · have hh : Valid ⟨(((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))), (((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))), (((((((d+a))+t2))+t4))), (((((((w+g+a))+t2))+t4)+((f2+b)))), (((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))+((((b+(b+(a+b+a))+t2))))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2613 a b d f2 g t2 t4 w h2 h5 h0 h4 h8 h3 u4 h6 h10 h1
  · exact d2615 a b f2 g t2 t4 w c0 v3
  · exact d2617 a b d f2 g t2 t4 t6 w c1 h1 h0 h9 h4 h7 h5 h2 c0
  · exact d2619 a b f2 g t2 t4 w v3 c2
  · exact d2620 a b d f2 g t2 t4 t6 w h0 h1 h2 h3 h4 h5 h6 h8 h9 v3 c1 c5 t
  · exact d2638 a b f2 g t2 t4 w v3 c2
  · exact d2640 a b f2 g t2 t4 w v3 c0
  · exact d2642 a b f2 g t2 t4 w h8 h1 h2 h4 c1 h0
  · exact d2644 a b f2 g t2 t4 w c4 v3


private theorem d2594 (a b d f2 g t2 t4 w : Nat)
  (h0 : (w < b))
  (h1 : (b < w+g))
  (h2 : (g < w))
  (h3 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : ((b+(a+b+a)) ≤ t2))
  (h6 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h7 : (a+(b+(a+b+a)) ≤ f2))
  (h8 : (f2 ≤ a+t2))
  (h9 : ((b+(b+(b+(a+b+a))+t2)) ≤ t4))
  (h10 : (3*((((w+g+a))+t2))+t4+2*((((d+a))+t2)) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2))+t4) < 2*(b+(b+(b+(a+b+a))+t2)) ∨ 3*(((((w+g+a))+t2))+t4)+2*((((d+a))+t2)) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(f2+b))))
  (tree : Walk 6 .banBoth ⟨(((b+(b+(a+b+a))+t2))), (((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4), (((((d+a))+t2))+t4), (((((w+g+a))+t2))+t4), ((f2+b)), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t5,_,_,c2,_,_,t⟩ |
    ⟨t5,f5,c0,c1,_,_,_,_,t⟩ |
    ⟨t5,_,_,c2,_,_,_,t⟩ |
    ⟨t5,c0,c1,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d2596 a b f2 g t2 t4 w h1 c0 h4 h2 h8 h0
  · exact d2598 a b f2 g t2 t4 w h0 c0 h1 h4 h2 h8
  · have hh : Valid ⟨((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4)), ((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4)), ((((((d+a))+t2))+t4)), ((((((w+g+a))+t2))+t4)), (((f2+b))), .short⟩ := validOf (m := .banBoth) (n := 5) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2600 a b d f2 g t2 t4 w h10 h0 h1 h8 h6 h3 h4 h5 h2 u4
  · exact d2602 a b f2 g t2 t4 w h8 h2 h0 h1 c2 h4
  · exact d2604 a b d f2 g t2 t4 t5 w h6 c1 h8 h5 h2 h1 h3 h9 c0 h0 h4
  · exact d2606 a b f2 g t2 t4 w c2 h8 h0 h2 h1 h4
  · exact d2608 a b d f2 g t2 t4 t5 w h8 h0 c0 h5 h3 h6 h2 h1 h4 c1 h9
  · exact d2609 a b d f2 g t2 t4 w h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 t
  · exact d2646 a b f2 g t2 t4 w h4 h0 h1 h2 h8 c0
  · exact d2648 a b f2 g t2 t4 w h4 h2 c0 h8 h0 h1


private theorem d2671 (a b d f2 g t2 t6 w : Nat)
  (h0 : (b < w+g))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : ((b+(a+b+a)) ≤ t2))
  (h3 : (a+(b+(a+b+a)) ≤ f2))
  (h4 : (3*((((w+g+a))+t2))+((b+(b+(a+b+a))+t2))+(f2+b)+2*((((d+a))+t2)) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2))+((b+(b+(a+b+a))+t2)))+(f2+b) < 2*(b+(b+(b+(a+b+a))+t2))))
  (h5 : ((((b+(b+(b+(a+b+a))+t2)))) ≤ t6))
  (h6 : (3*((((((w+g+a))+t2))+(f2+b)+((b+(b+(a+b+a))+t2))))+t6+2*((((((d+a))+t2))+((b+(b+(a+b+a))+t2)))) < 2*((((b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+((b+(b+(a+b+a))+t2))))) ∨ 3*(((((((w+g+a))+t2))+(f2+b)+((b+(b+(a+b+a))+t2))))+t6) < 2*(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+((b+(b+(a+b+a))+t2)))) ∨ 3*(((((((w+g+a))+t2))+(f2+b)+((b+(b+(a+b+a))+t2))))+t6)+2*((((((d+a))+t2))+((b+(b+(a+b+a))+t2)))) < 2*((((b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))))))
  (tree : Walk 4 .banBothL ⟨((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+((b+(b+(a+b+a))+t2))))), ((((b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+((b+(b+(a+b+a))+t2))))+t6), (((((((d+a))+t2))+((b+(b+(a+b+a))+t2))))+t6), (((((((w+g+a))+t2))+(f2+b)+((b+(b+(a+b+a))+t2))))+t6), (((((b+(b+(a+b+a))+t2))))), .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t7,c0,_,_,_,_,c5,t⟩ |
    ⟨t7,_,_,_,_,_,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · have hh : Valid ⟨(((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+((b+(b+(a+b+a))+t2)))))), (((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+((b+(b+(a+b+a))+t2)))))+((((b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+((b+(b+(a+b+a))+t2))))+t6)), ((((((((d+a))+t2))+((b+(b+(a+b+a))+t2))))+t6)), ((((((((w+g+a))+t2))+(f2+b)+((b+(b+(a+b+a))+t2))))+t6)), ((((((b+(b+(a+b+a))+t2)))))+((((b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+((b+(b+(a+b+a))+t2))))+t6)), .long⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2673 a b d f2 g t2 t6 w h1 h4 h3 h0 h2 h6 u4
  · have hh : Valid ⟨(((((b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+((b+(b+(a+b+a))+t2))))+t6)), (((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+((b+(b+(a+b+a))+t2)))))+((((b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+((b+(b+(a+b+a))+t2))))+t6)), ((((((((d+a))+t2))+((b+(b+(a+b+a))+t2))))+t6)), ((((((((w+g+a))+t2))+(f2+b)+((b+(b+(a+b+a))+t2))))+t6)), ((((((b+(b+(a+b+a))+t2)))))), .long⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2675 a b d f2 g t2 t6 w h1 u4 h3 h4 h6 h0 h2
  · exact d2677 a b d f2 g t2 t6 t7 w h2 h0 h4 c0 h3 h1 c5
  · exact t
  · exact d2679 a b d f2 g t2 t6 w c3 h0 h3 h4 h5 h2 h1
  · exact d2681 a b d f2 g t2 t6 w h2 h0 c3 h4 h1 h5 h3


private theorem d2693 (a b d f2 g t2 t7 w : Nat)
  (h0 : (b < w+g))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : ((b+(a+b+a)) ≤ t2))
  (h3 : (a+(b+(a+b+a)) ≤ f2))
  (h4 : (3*((((w+g+a))+t2))+((b+(b+(a+b+a))+t2))+(f2+b)+2*((((d+a))+t2)) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2))+((b+(b+(a+b+a))+t2)))+(f2+b) < 2*(b+(b+(b+(a+b+a))+t2))))
  (h5 : ((((((((w+g+a))+t2))+(f2+b)+((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))))) < ((((b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+((b+(b+(a+b+a))+t2)))))))
  (h6 : (((((b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+((b+(b+(a+b+a))+t2)))))+t7 < (((((((w+g+a))+t2))+(f2+b)+((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))))+((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+((b+(b+(a+b+a))+t2)))))))
  (tree : Walk 3 .banBothL ⟨(((((b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+((b+(b+(a+b+a))+t2)))))), (((((b+(b+(b+(a+b+a))+t2)))))+((((b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+((b+(b+(a+b+a))+t2)))))+t7), ((((((((d+a))+t2))+((b+(b+(a+b+a))+t2)))))+t7), ((((((((w+g+a))+t2))+(f2+b)+((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))))+t7), (((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+((b+(b+(a+b+a))+t2)))))+((((b+(b+(b+(a+b+a))+t2)))))+t7), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t8,_,_,_,_,c4,t⟩ |
    ⟨t8,f8,_,_,c2,_,_,_,t⟩ |
    ⟨t8,_,_,_,_,_,_,t⟩ |
    ⟨t8,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d2695 a b d f2 g t2 t7 w h3 h4 h0 h2 h6 h1 h5 c2
  · exact d2697 a b d f2 g t2 t7 w h4 h0 h5 h3 h1 c2 h2 h6
  · exact d2699 a b d f2 g t2 t7 w h0 h2 h1 c0 h4 h3
  · exact d2701 a b d f2 g t2 t7 w h0 h6 h2 h1 h4 h5 h3 c4
  · exact d2703 a b d f2 g t2 t7 w h4 h2 h3 h1 h0 c2
  · exact t
  · exact t
  · exact d2705 a b d f2 g t2 t7 w h1 h3 h4 c0 h2 h0
  · exact d2707 a b f2 g t2 t7 w h5 c1
  · exact d2709 a b f2 g t2 t7 w h5 c1


private theorem d2682 (a b d f2 g t2 w : Nat)
  (h0 : (b < w+g))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : ((b+(a+b+a)) ≤ t2))
  (h3 : (a+(b+(a+b+a)) ≤ f2))
  (h4 : (3*((((w+g+a))+t2))+((b+(b+(a+b+a))+t2))+(f2+b)+2*((((d+a))+t2)) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2))+((b+(b+(a+b+a))+t2)))+(f2+b) < 2*(b+(b+(b+(a+b+a))+t2))))
  (tree : Walk 4 .banBoth ⟨((((b+(b+(b+(a+b+a))+t2))))), ((((b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+((b+(b+(a+b+a))+t2))))), (((((((d+a))+t2))+((b+(b+(a+b+a))+t2))))), (((((((w+g+a))+t2))+(f2+b)+((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))))), ((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+((b+(b+(a+b+a))+t2))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t7,c0,c1,_,_,_,t⟩ |
    ⟨t7,f7,_,_,c2,_,_,_,t⟩ |
    ⟨t7,_,_,_,_,_,c5,t⟩ |
    ⟨t7,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · have hh : Valid ⟨(((((b+(b+(b+(a+b+a))+t2)))))), (((((b+(b+(b+(a+b+a))+t2)))))+((((b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+((b+(b+(a+b+a))+t2)))))), ((((((((d+a))+t2))+((b+(b+(a+b+a))+t2)))))), ((((((((w+g+a))+t2))+(f2+b)+((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))))), (((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+((b+(b+(a+b+a))+t2)))))), .long⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2684 a b d f2 g t2 w u4 h1 h4 h0 h2
  · have hh : Valid ⟨(((((b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+((b+(b+(a+b+a))+t2)))))), (((((b+(b+(b+(a+b+a))+t2)))))+((((b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+((b+(b+(a+b+a))+t2)))))), ((((((((d+a))+t2))+((b+(b+(a+b+a))+t2)))))), ((((((((w+g+a))+t2))+(f2+b)+((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))))), (((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+((b+(b+(a+b+a))+t2)))))+((((b+(b+(b+(a+b+a))+t2)))))), .long⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2686 a b d f2 g t2 w h1 u4 h0 h4 h2
  · exact d2688 a b f2 g t2 w c0 v3
  · exact d2690 a b d f2 g t2 t7 w h1 h0 c0 h3 h2 h4 c1
  · exact d2692 a b f2 g t2 w v3 c2
  · exact d2693 a b d f2 g t2 t7 w h0 h1 h2 h3 h4 v3 c5 t
  · exact d2711 a b f2 g t2 w v3 c2
  · exact d2713 a b f2 g t2 w c0 v3
  · exact d2715 a b d f2 g t2 w c3
  · exact d2717 a b d f2 g t2 w c3


private theorem d2658 (a b d f2 g t2 w : Nat)
  (h0 : (b < w+g))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : ((b+(a+b+a)) ≤ t2))
  (h3 : (a+(b+(a+b+a)) ≤ f2))
  (h4 : (3*((((w+g+a))+t2))+((b+(b+(a+b+a))+t2))+(f2+b)+2*((((d+a))+t2)) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2))+((b+(b+(a+b+a))+t2)))+(f2+b) < 2*(b+(b+(b+(a+b+a))+t2))))
  (tree : Walk 5 .banBoth ⟨(((b+(b+(b+(a+b+a))+t2)))), (((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+((b+(b+(a+b+a))+t2)))), ((((((d+a))+t2))+((b+(b+(a+b+a))+t2)))), ((((((w+g+a))+t2))+(f2+b)+((b+(b+(a+b+a))+t2)))), ((((b+(b+(a+b+a))+t2)))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t6,_,_,c2,_,_,t⟩ |
    ⟨t6,f6,c0,c1,_,_,_,_,t⟩ |
    ⟨t6,_,_,c2,_,_,_,t⟩ |
    ⟨t6,c0,c1,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d2660 a b d f2 g t2 w h1 h0 h2 c0 h3 h4
  · exact d2662 a b d f2 g t2 w h2 h0 c0 h4 h1 h3
  · have hh : Valid ⟨((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+((b+(b+(a+b+a))+t2))))), ((((b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+((b+(b+(a+b+a))+t2))))), (((((((d+a))+t2))+((b+(b+(a+b+a))+t2))))), (((((((w+g+a))+t2))+(f2+b)+((b+(b+(a+b+a))+t2))))), (((((b+(b+(a+b+a))+t2))))), .short⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2664 a b d f2 g t2 w h2 h4 h0 u4 h3 h1
  · exact d2666 a b d f2 g t2 w h1 h3 c2 h0 h2 h4
  · exact d2668 a b d f2 g t2 t6 w h3 c0 h4 h1 h0 h2 c1
  · exact d2670 a b d f2 g t2 w h4 h0 h1 h3 c2 h2
  · exact d2671 a b d f2 g t2 t6 w h0 h1 h2 h3 h4 c0 c1 t
  · exact d2682 a b d f2 g t2 w h0 h1 h2 h3 h4 t
  · exact d2719 a b d f2 g t2 w h3 c0 h0 h4 h2 h1
  · exact d2721 a b d f2 g t2 w h1 h3 h2 c0 h4 h0


private theorem d2657 (a b d f2 g t2 w : Nat)
  (h0 : (b < w+g))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : ((b+(a+b+a)) ≤ t2))
  (h3 : (a+(b+(a+b+a)) ≤ f2))
  (h4 : (3*((((w+g+a))+t2))+((b+(b+(a+b+a))+t2))+(f2+b)+2*((((d+a))+t2)) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2))+((b+(b+(a+b+a))+t2)))+(f2+b) < 2*(b+(b+(b+(a+b+a))+t2))))
  (tree : Walk 6 .banBothV ⟨((b+(b+(b+(a+b+a))+t2))), (((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+((b+(b+(a+b+a))+t2))), (((((d+a))+t2))+((b+(b+(a+b+a))+t2))), (((((w+g+a))+t2))+(f2+b)+((b+(b+(a+b+a))+t2))), (((b+(b+(a+b+a))+t2))), .forced⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t5,c0,c1,_,_,_,t⟩ |
    ⟨t5,c0,_,_,_,_,c5,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · exact d2658 a b d f2 g t2 w h0 h1 h2 h3 h4 t
  · exact t
  · exact d2723 a b d f2 g t2 t5 w c1 c0 h4 h2 h3 h0 h1
  · exact d2725 a b d f2 g t2 t5 w h4 h2 h0 h3 c0 c5 h1
  · exact d2727 a b d f2 g t2 w h3 c3 h2 h1 h4 h0
  · exact d2729 a b d f2 g t2 w h4 h1 c3 h0 h2 h3


private theorem d2587 (a b d f2 g t2 w : Nat)
  (h0 : (w < b))
  (h1 : (b < w+g))
  (h2 : (g < w))
  (h3 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : ((b+(a+b+a)) ≤ t2))
  (h6 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h7 : (a+(b+(a+b+a)) ≤ f2))
  (h8 : (f2 ≤ a+t2))
  (tree : Walk 7 .banBoth ⟨((b+(b+(a+b+a))+t2)), (b+(b+(b+(a+b+a))+t2)), ((((d+a))+t2)), ((((w+g+a))+t2)), (f2+b), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t4,c0,c1,_,_,_,t⟩ |
    ⟨t4,f4,_,_,c2,_,_,_,t⟩ |
    ⟨t4,c0,_,_,_,_,c5,t⟩ |
    ⟨t4,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,c4,t⟩
  · have hh : Valid ⟨(((b+(b+(a+b+a))+t2))), (((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))), (((((d+a))+t2))), (((((w+g+a))+t2))), ((f2+b)), .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2589 a b g t2 w h2 u4 h0 h1 h4
  · have hh : Valid ⟨((b+(b+(b+(a+b+a))+t2))), (((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))), (((((d+a))+t2))), (((((w+g+a))+t2))), ((f2+b)+((b+(b+(a+b+a))+t2))), .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2591 a b g t2 w u4 h2 h1 h0 h4
  · exact d2593 a b f2 g t2 w h1 h2 h4 h7 c0 h0
  · exact d2594 a b d f2 g t2 t4 w h0 h1 h2 h3 h4 h5 h6 h7 h8 c0 c1 t
  · exact d2650 a b f2 g t2 w h7 h1 h4 c2 h2 h0
  · exact d2652 a b f2 g t2 t4 w h1 h8 h2 h4 c0 h0 c5
  · exact d2654 a b f2 g t2 w h2 h0 h4 h7 h1 c2
  · exact d2656 a b f2 g t2 w h2 h7 c0 h4 h1 h0
  · exact d2657 a b d f2 g t2 w h1 h4 h5 h7 c3 t
  · exact d2731 a b d f2 g t2 w c3 h4 h1 h7 h5 c4


private theorem d2761 (a b d f2 g t2 t4 t6 w : Nat)
  (h0 : (w < b))
  (h1 : (b < w+g))
  (h2 : (g < w))
  (h3 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : ((b+(a+b+a)) ≤ t2))
  (h6 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h7 : (f2 ≤ a+t2))
  (h8 : (((((((w+g+a))+t2))+t4)+f2) < (((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))))
  (h9 : (3*((((((w+g+a))+t2))+t4)+f2)+t6+2*((((((d+a))+t2))+t4)) < 2*((((b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))) ∨ 3*(((((((w+g+a))+t2))+t4)+f2)+t6) < 2*(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4)) ∨ 3*(((((((w+g+a))+t2))+t4)+f2)+t6)+2*((((((d+a))+t2))+t4)) < 2*((((b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4)))))
  (h10 : ((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))+t6 < ((((((w+g+a))+t2))+t4)+f2)+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))))
  (tree : Walk 4 .banBothL ⟨((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))), ((((b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))+t6), (((((((d+a))+t2))+t4))+t6), (((((((w+g+a))+t2))+t4)+f2)+t6), (((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))+(((b+(b+(b+(a+b+a))+t2))))+t6), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t7,_,_,_,_,c4,t⟩ |
    ⟨t7,f7,_,_,c2,_,_,_,t⟩ |
    ⟨t7,_,_,_,_,_,_,t⟩ |
    ⟨t7,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨(((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4)))), (((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4)))+((((b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))+t6)), ((((((((d+a))+t2))+t4))+t6)), ((((((((w+g+a))+t2))+t4)+f2)+t6)), ((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))+(((b+(b+(b+(a+b+a))+t2))))+t6)), .long⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2763 a b d f2 g t2 t4 t6 w h4 h3 h5 h2 h0 h9 h10 h6 h1 h7 u4
  · have hh : Valid ⟨(((((b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))+t6)), (((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4)))+((((b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))+t6)), ((((((((d+a))+t2))+t4))+t6)), ((((((((w+g+a))+t2))+t4)+f2)+t6)), ((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))+(((b+(b+(b+(a+b+a))+t2))))+t6)+((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4)))), .long⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2765 a b d f2 g t2 t4 t6 w u4 h1 h5 h10 h7 h3 h4 h9 h0 h6 h2
  · exact d2767 a b f2 g t2 t4 t6 w c0 h7 h1 h5 h2 h0 h4
  · exact d2769 a b d f2 g t2 t4 t6 w h3 h4 h5 h0 h6 h9 h1 h7 h8 h2 h10 c4
  · exact d2771 a b f2 g t2 t4 t6 w h1 h7 c2 h0 h4 h5 h2
  · exact t
  · exact t
  · exact d2773 a b f2 g t2 t4 t6 w h5 h0 c0 h2 h7 h1 h4
  · exact d2775 a b f2 g t2 t4 t6 w h8 c1
  · exact d2777 a b f2 g t2 t4 t6 w c1 h8


private theorem d2750 (a b d f2 g t2 t4 w : Nat)
  (h0 : (w < b))
  (h1 : (b < w+g))
  (h2 : (g < w))
  (h3 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : ((b+(a+b+a)) ≤ t2))
  (h6 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h7 : (a+(b+(a+b+a)) ≤ f2))
  (h8 : (f2 ≤ a+t2))
  (h9 : (((b+(b+(a+b+a))+t2)) ≤ t4))
  (h10 : (3*(((((w+g+a))+t2))+t4)+f2+2*(((((d+a))+t2))+t4) < 2*(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4)) ∨ 3*(((((w+g+a))+t2))+t4)+f2 < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4)))
  (tree : Walk 5 .banBoth ⟨(((b+(b+(b+(a+b+a))+t2)))), (((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4)), ((((((d+a))+t2))+t4)), ((((((w+g+a))+t2))+t4)+f2), ((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4)), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t6,c0,c1,_,_,_,t⟩ |
    ⟨t6,f6,_,_,c2,_,_,_,t⟩ |
    ⟨t6,_,c1,_,_,_,c5,t⟩ |
    ⟨t6,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · have hh : Valid ⟨((((b+(b+(b+(a+b+a))+t2))))), ((((b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))), (((((((d+a))+t2))+t4))), (((((((w+g+a))+t2))+t4)+f2)), (((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2752 a b d f2 g t2 t4 w h5 h4 h0 h8 u4 h10 h1 h3 h6 h2
  · have hh : Valid ⟨((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))), ((((b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))), (((((((d+a))+t2))+t4))), (((((((w+g+a))+t2))+t4)+f2)), (((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4))+(((b+(b+(b+(a+b+a))+t2))))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2754 a b d f2 g t2 t4 w h0 h10 u4 h3 h4 h2 h6 h8 h5 h1
  · exact d2756 a b f2 g t2 t4 w c0 v3
  · exact d2758 a b d f2 g t2 t4 t6 w h9 h0 c1 h2 h4 h5 c0 h1 h7
  · exact d2760 a b f2 g t2 t4 w c2 v3
  · exact d2761 a b d f2 g t2 t4 t6 w h0 h1 h2 h3 h4 h5 h6 h8 v3 c1 c5 t
  · exact d2779 a b f2 g t2 t4 w c2 v3
  · exact d2781 a b f2 g t2 t4 w c0 v3
  · exact d2783 a b f2 g t2 t4 w h2 c1 h4 h8 h0 h1
  · exact d2785 a b f2 g t2 t4 w v3 c4


private theorem d2739 (a b d f2 g t2 t4 w : Nat)
  (h0 : (w < b))
  (h1 : (b < w+g))
  (h2 : (g < w))
  (h3 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : ((b+(a+b+a)) ≤ t2))
  (h6 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h7 : (a+(b+(a+b+a)) ≤ f2))
  (h8 : (f2 ≤ a+t2))
  (h9 : (((b+(b+(a+b+a))+t2)) ≤ t4))
  (h10 : (3*((((w+g+a))+t2))+t4+2*((((d+a))+t2)) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2))+t4) < 2*(b+(b+(b+(a+b+a))+t2)) ∨ 3*(((((w+g+a))+t2))+t4)+2*((((d+a))+t2)) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+f2)))
  (tree : Walk 6 .banBothL ⟨((b+(b+(b+(a+b+a))+t2))), (((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4), (((((d+a))+t2))+t4), (((((w+g+a))+t2))+t4), f2, .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t5,_,_,c2,_,_,t⟩ |
    ⟨t5,f5,c0,c1,_,_,_,_,t⟩ |
    ⟨t5,_,_,_,_,_,_,t⟩ |
    ⟨t5,_,_,_,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d2741 a b f2 g t2 t4 w h2 h4 h1 c0 h0 h8
  · exact d2743 a b f2 g t2 t4 w h2 h8 h4 h1 c0 h0
  · have hh : Valid ⟨((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4)), (((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+t4)), ((((((d+a))+t2))+t4)), ((((((w+g+a))+t2))+t4)), f2, .short⟩ := validOf (m := .banBoth) (n := 5) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2745 a b d f2 g t2 t4 w h4 h6 h3 h1 h2 u4 h5 h8 h10 h0
  · exact d2747 a b f2 g t2 t4 w c2 h8 h4 h0 h1 h2
  · exact d2749 a b d f2 g t2 t4 t5 w c0 h5 h6 h1 h4 h8 c1 h2 h9 h0 h3
  · exact t
  · exact t
  · exact d2750 a b d f2 g t2 t4 w h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 c2 t
  · exact d2787 a b f2 g t2 t4 w h4 h8 h0 h1 h2 c0
  · exact d2789 a b f2 g t2 t4 w h4 h1 h0 h2 h8 c0


private theorem d2804 (a b d f2 g t2 t6 w : Nat)
  (h0 : (b < w+g))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : ((b+(a+b+a)) ≤ t2))
  (h3 : (a+(b+(a+b+a)) ≤ f2))
  (h4 : (3*((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2))+f2+2*((((d+a))+t2)) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2)))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (h5 : (((((b+(b+(a+b+a))+t2)))) ≤ t6))
  (h6 : (3*((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+t6+2*((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2)))) < 2*(((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))) ∨ 3*(((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+t6) < 2*((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))) ∨ 3*(((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+t6)+2*((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2)))) < 2*(((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))))))
  (tree : Walk 4 .banBothL ⟨(((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))), (((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6), (((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6), (((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+t6), ((((b+(b+(b+(a+b+a))+t2))))), .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t7,c0,_,_,_,_,c5,t⟩ |
    ⟨t7,_,_,_,_,_,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · have hh : Valid ⟨((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))), ((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6)), ((((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6)), ((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+t6)), (((((b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6)), .long⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2806 a b d f2 g t2 t6 w h1 h3 h2 h0 h4 h6 u4
  · have hh : Valid ⟨((((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6)), ((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6)), ((((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6)), ((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+t6)), (((((b+(b+(b+(a+b+a))+t2)))))), .long⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2808 a b d f2 g t2 t6 w h1 h4 h0 u4 h2 h3 h6
  · exact d2810 a b d f2 g t2 t6 t7 w h0 h3 h1 c0 h4 h2 c5
  · exact t
  · exact d2812 a b d f2 g t2 t6 w h2 h4 c3 h0 h1 h5 h3
  · exact d2814 a b d f2 g t2 t6 w h2 h0 h1 c3 h3 h5 h4


private theorem d2827 (a b d f2 g t2 t8 w : Nat)
  (h0 : (b < w+g))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : ((b+(a+b+a)) ≤ t2))
  (h3 : (a+(b+(a+b+a)) ≤ f2))
  (h4 : (3*((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2))+f2+2*((((d+a))+t2)) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2)))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (h5 : ((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2))))) < (((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))
  (h6 : (((((((b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+t8 < ((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))))
  (tree : Walk 2 .banBothL ⟨(((((((b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))), (((((((b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+t8), (((((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+t8), (((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2))))))+t8), (((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2))))))+t8), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t9,_,_,_,_,c4,t⟩ |
    ⟨t9,f9,_,_,c2,_,_,_,t⟩ |
    ⟨t9,_,_,_,_,_,_,t⟩ |
    ⟨t9,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d2829 a b d f2 g t2 t8 w h5 h6 h3 h1 h0 h2 h4 c2
  · exact d2831 a b d f2 g t2 t8 w h4 h1 c2 h0 h5 h6 h3 h2
  · exact d2833 a b d f2 g t2 t8 w h4 h3 h1 h2 c0 h0
  · exact d2835 a b d f2 g t2 t8 w h1 h4 h3 h2 h0 h6 h5 c4
  · exact d2837 a b d f2 g t2 t8 w h2 c2 h4 h1 h0 h3
  · exact t
  · exact t
  · exact d2839 a b d f2 g t2 t8 w h2 h4 h3 h1 h0 c0
  · exact d2841 a b f2 g t2 t8 w c1 h5
  · exact d2843 a b f2 g t2 t8 w h5 c1


private theorem d2816 (a b d f2 g t2 w : Nat)
  (h0 : (b < w+g))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : ((b+(a+b+a)) ≤ t2))
  (h3 : (a+(b+(a+b+a)) ≤ f2))
  (h4 : (3*((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2))+f2+2*((((d+a))+t2)) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2)))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (h5 : ((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2))))) < (((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))
  (tree : Walk 3 .banBoth ⟨((((((b+(b+(a+b+a))+t2)))))), ((((((b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))), ((((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))), ((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))))), ((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t8,c0,c1,_,_,_,t⟩ |
    ⟨t8,f8,_,_,c2,_,_,_,t⟩ |
    ⟨t8,_,_,_,_,_,c5,t⟩ |
    ⟨t8,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · have hh : Valid ⟨(((((((b+(b+(a+b+a))+t2))))))), (((((((b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))), (((((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))), (((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2))))))), (((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))), .long⟩ := validOf (m := .banBoth) (n := 2) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2818 a b d f2 g t2 w h0 h1 h2 h3 u4 h4
  · have hh : Valid ⟨(((((((b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))), (((((((b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))), (((((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))), (((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2))))))), (((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2))))))), .long⟩ := validOf (m := .banBoth) (n := 2) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2820 a b d f2 g t2 w h4 h2 h3 h0 h1 u4
  · exact d2822 a b f2 g t2 w h5 c0
  · exact d2824 a b d f2 g t2 t8 w h0 c0 h2 c1 h4 h1 h3
  · exact d2826 a b f2 g t2 w c2 h5
  · exact d2827 a b d f2 g t2 t8 w h0 h1 h2 h3 h4 h5 c5 t
  · exact d2845 a b f2 g t2 w h5 c2
  · exact d2847 a b f2 g t2 w h5 c0
  · exact d2849 a b d f2 g t2 w c3
  · exact d2851 a b d f2 g t2 w c3


private theorem d2852 (a b d f2 g t2 w : Nat)
  (h0 : (b < w+g))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : ((b+(a+b+a)) ≤ t2))
  (h3 : (a+(b+(a+b+a)) ≤ f2))
  (h4 : (3*((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2))+f2+2*((((d+a))+t2)) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2)))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (h5 : ((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2))))) < (((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))
  (tree : Walk 3 .banBoth ⟨((((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))), ((((((b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))), ((((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))), ((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))))), ((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2)))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t8,_,_,_,_,c4,t⟩ |
    ⟨t8,f8,_,_,c2,_,_,_,t⟩ |
    ⟨t8,_,_,_,_,c4,_,t⟩ |
    ⟨t8,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d2854 a b f2 g t2 w c2 v3 h5
  · exact d2856 a b f2 g t2 w h5 c2 v3
  · exact d2858 a b d f2 g t2 w h4 h0 c0 h2 h1 h3
  · exact d2860 a b f2 g t2 w h5 v3 c4
  · exact d2862 a b d f2 g t2 w h4 h3 h2 h1 h0 c2
  · exact d2864 a b f2 g t2 w c4 h5 v3
  · exact d2866 a b d f2 g t2 w h4 h0 h2 c2 h1 h3
  · exact d2868 a b d f2 g t2 w h2 h3 c0 h0 h1 h4
  · exact d2870 a b f2 g t2 w c1 h5
  · exact d2872 a b f2 g t2 w h5 c1


private theorem d2879 (a b d f2 g t2 t7 w : Nat)
  (h0 : (b < w+g))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : ((b+(a+b+a)) ≤ t2))
  (h3 : (a+(b+(a+b+a)) ≤ f2))
  (h4 : (3*((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2))+f2+2*((((d+a))+t2)) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2)))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (h5 : ((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2))))) < (((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))
  (h6 : ((((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+t7 < (((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))
  (tree : Walk 3 .banBothL ⟨((((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))), ((((((b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+t7), ((((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+t7), ((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))))+t7), ((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2)))))+t7), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t8,_,_,_,_,c4,t⟩ |
    ⟨t8,f8,_,_,c2,_,_,_,t⟩ |
    ⟨t8,_,_,_,_,_,_,t⟩ |
    ⟨t8,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d2881 a b d f2 g t2 t7 w h6 h0 h5 h3 c2 h4 h1 h2
  · exact d2883 a b d f2 g t2 t7 w h4 h5 h6 h0 c2 h1 h3 h2
  · exact d2885 a b d f2 g t2 t7 w h1 h0 h3 c0 h2 h4
  · exact d2887 a b d f2 g t2 t7 w h2 h1 h4 h3 h5 h6 h0 c4
  · exact d2889 a b d f2 g t2 t7 w c2 h4 h1 h2 h3 h0
  · exact t
  · exact t
  · exact d2891 a b d f2 g t2 t7 w c0 h1 h2 h3 h0 h4
  · exact d2893 a b f2 g t2 t7 w c1 h5
  · exact d2895 a b f2 g t2 t7 w h5 c1


private theorem d2815 (a b d f2 g t2 w : Nat)
  (h0 : (b < w+g))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : ((b+(a+b+a)) ≤ t2))
  (h3 : (a+(b+(a+b+a)) ≤ f2))
  (h4 : (3*((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2))+f2+2*((((d+a))+t2)) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2)))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (tree : Walk 4 .banBoth ⟨(((((b+(b+(a+b+a))+t2))))), (((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))), (((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))), (((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2))))), (((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t7,c0,c1,_,_,_,t⟩ |
    ⟨t7,f7,_,_,c2,_,_,_,t⟩ |
    ⟨t7,_,_,_,_,_,c5,t⟩ |
    ⟨t7,_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · exact d2816 a b d f2 g t2 w h0 h1 h2 h3 h4 v3 t
  · exact d2852 a b d f2 g t2 w h0 h1 h2 h3 h4 v3 t
  · exact d2874 a b f2 g t2 w v3 c0
  · exact d2876 a b d f2 g t2 t7 w h1 c0 h0 c1 h3 h2 h4
  · exact d2878 a b f2 g t2 w c2 v3
  · exact d2879 a b d f2 g t2 t7 w h0 h1 h2 h3 h4 v3 c5 t
  · exact d2897 a b f2 g t2 w c2 v3
  · exact d2899 a b d f2 g t2 w c2
  · exact d2901 a b d f2 g t2 w c3
  · exact d2903 a b d f2 g t2 w c3


private theorem d2791 (a b d f2 g t2 w : Nat)
  (h0 : (b < w+g))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : ((b+(a+b+a)) ≤ t2))
  (h3 : (a+(b+(a+b+a)) ≤ f2))
  (h4 : (3*((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2))+f2+2*((((d+a))+t2)) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2)))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (tree : Walk 5 .banBoth ⟨((((b+(b+(a+b+a))+t2)))), ((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))), ((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2)))), ((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2)))), (((b+(b+(b+(a+b+a))+t2)))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t6,_,_,c2,_,_,t⟩ |
    ⟨t6,f6,c0,c1,_,_,_,_,t⟩ |
    ⟨t6,_,_,c2,_,_,_,t⟩ |
    ⟨t6,c0,c1,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d2793 a b d f2 g t2 w h0 c0 h4 h2 h3 h1
  · exact d2795 a b d f2 g t2 w h3 h1 c0 h0 h2 h4
  · have hh : Valid ⟨(((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))), (((((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))), (((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))), (((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))), ((((b+(b+(b+(a+b+a))+t2))))), .short⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2797 a b d f2 g t2 w h4 h0 h3 h2 h1 u4
  · exact d2799 a b d f2 g t2 w h4 h2 h0 h1 c2 h3
  · exact d2801 a b d f2 g t2 t6 w c0 h3 h0 h1 c1 h4 h2
  · exact d2803 a b d f2 g t2 w h2 h1 h4 c2 h0 h3
  · exact d2804 a b d f2 g t2 t6 w h0 h1 h2 h3 h4 c0 c1 t
  · exact d2815 a b d f2 g t2 w h0 h1 h2 h3 h4 t
  · exact d2905 a b d f2 g t2 w h0 h2 h4 c0 h1 h3
  · exact d2907 a b d f2 g t2 w h3 h0 h4 h2 h1 c0


private theorem d2941 (a b d f2 g t2 t6 t8 w : Nat)
  (h0 : (b < w+g))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : ((b+(a+b+a)) ≤ t2))
  (h3 : (a+(b+(a+b+a)) ≤ f2))
  (h4 : (3*((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2))+f2+2*((((d+a))+t2)) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2)))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (h5 : (((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))) ≤ t6))
  (h6 : (((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+t6)+((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2)))))) < ((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6))))
  (h7 : (3*((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+t6)+((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))))+t8+2*((((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6)) < 2*(((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6))) ∨ 3*(((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+t6)+((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))))+t8) < 2*((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6)) ∨ 3*(((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+t6)+((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))))+t8)+2*((((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6)) < 2*(((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6))+((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6)))))
  (h8 : (((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6))+t8 < ((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+t6)+((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6))))
  (tree : Walk 2 .banBothL ⟨(((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6))), (((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6))+t8), (((((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6))+t8), (((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+t6)+((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))))+t8), (((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6))+((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+t8), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t9,c0,c1,_,_,c4,t⟩ |
    ⟨t9,f9,_,_,c2,_,_,_,t⟩ |
    ⟨t9,_,_,_,_,_,_,t⟩ |
    ⟨t9,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨((((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6)))), ((((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6)))+(((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6))+t8)), ((((((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6))+t8)), ((((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+t6)+((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))))+t8)), ((((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6))+((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+t8)), .long⟩ := validOf (m := .banBoth) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2943 a b d f2 g t2 t6 t8 w h3 h7 h8 h4 h2 h1 h0 u4
  · have hh : Valid ⟨((((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6))+t8)), ((((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6)))+(((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6))+t8)), ((((((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6))+t8)), ((((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+t6)+((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))))+t8)), ((((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6))+((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+t8)+(((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6)))), .long⟩ := validOf (m := .banBoth) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2945 a b d f2 g t2 t6 t8 w u4 h0 h7 h1 h8 h2 h4 h3
  · exact d2947 a b d f2 g t2 t6 t8 w h3 h1 h0 c0 h2 h5 h4
  · exact d2949 a b d f2 g t2 t6 t8 t9 w h8 h6 h4 c1 h2 h3 h1 c0 h0 c4
  · exact d2951 a b d f2 g t2 t6 t8 w h5 h2 h0 h4 c2 h1 h3
  · exact t
  · exact t
  · exact d2953 a b d f2 g t2 t6 t8 w h2 h0 h3 h4 h1 h5 c0
  · exact d2955 a b f2 g t2 t6 t8 w h6 c1
  · exact d2957 a b f2 g t2 t6 t8 w h6 c1


private theorem d2930 (a b d f2 g t2 t6 w : Nat)
  (h0 : (b < w+g))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : ((b+(a+b+a)) ≤ t2))
  (h3 : (a+(b+(a+b+a)) ≤ f2))
  (h4 : (3*((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2))+f2+2*((((d+a))+t2)) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2)))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (h5 : (((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))) ≤ t6))
  (h6 : (3*((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+t6+2*((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2)))) < 2*(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))) ∨ 3*(((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+t6) < 2*((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))) ∨ 3*(((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+t6)+2*((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2)))) < 2*(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2)))))))
  (tree : Walk 3 .banBoth ⟨((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))), ((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6)), ((((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6)), ((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+t6)+((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2)))))), ((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6)), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t8,c0,c1,_,_,_,t⟩ |
    ⟨t8,f8,_,_,c2,_,_,_,t⟩ |
    ⟨t8,_,c1,_,_,_,c5,t⟩ |
    ⟨t8,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · have hh : Valid ⟨(((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))), (((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6))), (((((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6))), (((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+t6)+((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))))), (((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6))), .long⟩ := validOf (m := .banBoth) (n := 2) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2932 a b d f2 g t2 t6 w h1 h0 h3 h6 h2 h4 u4
  · have hh : Valid ⟨(((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6))), (((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6))), (((((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6))), (((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+t6)+((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))))), (((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6))+((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))), .long⟩ := validOf (m := .banBoth) (n := 2) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2934 a b d f2 g t2 t6 w h4 h3 h0 h2 h1 h6 u4
  · exact d2936 a b f2 g t2 t6 w v3 c0
  · exact d2938 a b d f2 g t2 t6 t8 w h3 h4 c1 h2 h0 c0 h5 h1
  · exact d2940 a b f2 g t2 t6 w v3 c2
  · exact d2941 a b d f2 g t2 t6 t8 w h0 h1 h2 h3 h4 h5 v3 c1 c5 t
  · exact d2959 a b f2 g t2 t6 w v3 c2
  · exact d2961 a b f2 g t2 t6 w v3 c0
  · exact d2963 a b d f2 g t2 t6 w h4 h3 c1 h2 h1 h0
  · exact d2965 a b f2 g t2 t6 w v3 c4


private theorem d2915 (a b d f2 g t2 t6 w : Nat)
  (h0 : (b < w+g))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : ((b+(a+b+a)) ≤ t2))
  (h3 : (a+(b+(a+b+a)) ≤ f2))
  (h4 : (3*((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2))+f2+2*((((d+a))+t2)) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2)))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (h5 : (((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))) ≤ t6))
  (h6 : (3*((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+t6+2*((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2)))) < 2*(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))) ∨ 3*(((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+t6) < 2*((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))) ∨ 3*(((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+t6)+2*((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2)))) < 2*(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2)))))))
  (tree : Walk 4 .banBoth ⟨(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))), (((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6), (((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6), (((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+t6), ((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t7,_,_,c2,_,_,t⟩ |
    ⟨t7,f7,c0,c1,_,_,_,_,t⟩ |
    ⟨t7,_,_,c2,_,_,_,t⟩ |
    ⟨t7,c0,c1,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d2917 a b d f2 g t2 t6 w h2 h1 h0 h4 h3 c0
  · exact d2919 a b d f2 g t2 t6 w h1 h2 h3 h0 h4 c0
  · have hh : Valid ⟨((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6)), ((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6)), ((((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+t6)), ((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+t6)), (((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2)))))), .short⟩ := validOf (m := .banBoth) (n := 3) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2921 a b d f2 g t2 t6 w h1 h3 h6 h0 h4 h2 u4
  · exact d2923 a b d f2 g t2 t6 w h0 h4 h3 c2 h2 h1
  · exact d2925 a b d f2 g t2 t6 t7 w h3 c0 c1 h0 h2 h4 h5 h1
  · exact d2927 a b d f2 g t2 t6 w h4 h1 h0 c2 h3 h2
  · exact d2929 a b d f2 g t2 t6 t7 w h2 c1 h5 h1 h3 h0 c0 h4
  · exact d2930 a b d f2 g t2 t6 w h0 h1 h2 h3 h4 h5 h6 t
  · exact d2967 a b d f2 g t2 t6 w h0 c0 h1 h2 h3 h4
  · exact d2969 a b d f2 g t2 t6 w h0 c0 h1 h2 h4 h3


private theorem d2992 (a b d f2 g t2 t8 w : Nat)
  (h0 : (b < w+g))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : ((b+(a+b+a)) ≤ t2))
  (h3 : (a+(b+(a+b+a)) ≤ f2))
  (h4 : (3*((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))+2*((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2)))) < 2*(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))) ∨ 3*(((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2)))) < 2*((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))
  (h5 : (((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))) ≤ t8))
  (h6 : (3*((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+t8+2*((((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))) < 2*(((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))) ∨ 3*(((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+t8) < 2*((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))) ∨ 3*(((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+t8)+2*((((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))) < 2*(((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))))
  (tree : Walk 2 .banBothL ⟨(((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))), (((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+t8), (((((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+t8), (((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+t8), (((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))), .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t9,c0,_,_,_,_,c5,t⟩ |
    ⟨t9,_,_,_,_,_,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · have hh : Valid ⟨((((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))), ((((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))+(((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+t8)), ((((((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+t8)), ((((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+t8)), ((((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))+(((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+t8)), .long⟩ := validOf (m := .banBoth) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2994 a b d f2 g t2 t8 w h6 h2 h0 h4 h1 h3 u4
  · have hh : Valid ⟨((((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+t8)), ((((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))+(((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+t8)), ((((((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+t8)), ((((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+t8)), ((((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))), .long⟩ := validOf (m := .banBoth) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2996 a b d f2 g t2 t8 w u4 h4 h6 h2 h1 h0 h3
  · exact d2998 a b d f2 g t2 t8 t9 w c0 h2 h3 h1 h4 h0 c5
  · exact t
  · exact d3000 a b d f2 g t2 t8 w h0 h3 c3 h1 h4 h2 h5
  · exact d3002 a b d f2 g t2 t8 w h2 h4 h0 c3 h5 h1 h3


private theorem d3014 (a b d f2 g t2 t9 w : Nat)
  (h0 : (b < w+g))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : ((b+(a+b+a)) ≤ t2))
  (h3 : (a+(b+(a+b+a)) ≤ f2))
  (h4 : (3*((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))+2*((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2)))) < 2*(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))) ∨ 3*(((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2)))) < 2*((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))
  (h5 : ((((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))) < (((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))))
  (h6 : ((((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))+t9 < (((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))+(((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))))
  (tree : Walk 1 .banBothL ⟨((((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))), ((((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))+(((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))+t9), ((((((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))+t9), ((((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))+t9), ((((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))+(((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))+t9), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t10,_,_,_,_,c4,t⟩ |
    ⟨t10,f10,_,_,c2,_,_,_,t⟩ |
    ⟨t10,_,_,_,_,_,_,t⟩ |
    ⟨t10,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d3016 a b d f2 g t2 t9 w h3 h6 h2 h1 h4 h0 h5 c2
  · exact d3018 a b d f2 g t2 t9 w h0 h5 h1 h2 h6 h4 c2 h3
  · exact d3020 a b d f2 g t2 t9 w h4 h0 h1 h3 c0 h2
  · exact d3022 a b d f2 g t2 t9 w h2 h0 h4 h1 h5 h3 h6 c4
  · exact d3024 a b d f2 g t2 t9 w c2 h0 h4 h1 h3 h2
  · exact t
  · exact t
  · exact d3026 a b d f2 g t2 t9 w h1 c0 h0 h2 h4 h3
  · exact d3028 a b f2 g t2 t9 w c1 h5
  · exact d3030 a b f2 g t2 t9 w c1 h5


private theorem d3003 (a b d f2 g t2 w : Nat)
  (h0 : (b < w+g))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : ((b+(a+b+a)) ≤ t2))
  (h3 : (a+(b+(a+b+a)) ≤ f2))
  (h4 : (3*((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))+2*((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2)))) < 2*(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))) ∨ 3*(((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2)))) < 2*((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))
  (tree : Walk 2 .banBoth ⟨(((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))), (((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))), (((((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))), (((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))), (((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t9,c0,c1,_,_,_,t⟩ |
    ⟨t9,f9,_,_,c2,_,_,_,t⟩ |
    ⟨t9,_,_,_,_,_,c5,t⟩ |
    ⟨t9,_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · have hh : Valid ⟨((((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))), ((((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))+(((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))), ((((((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))), ((((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))), ((((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))), .long⟩ := validOf (m := .banBoth) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d3005 a b d f2 g t2 w h1 h4 h0 h3 h2 u4
  · have hh : Valid ⟨((((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))), ((((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))+(((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))), ((((((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))), ((((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))), ((((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))+(((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))))), .long⟩ := validOf (m := .banBoth) (n := 1) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d3007 a b d f2 g t2 w h1 h3 u4 h0 h4 h2
  · exact d3009 a b f2 g t2 w v3 c0
  · exact d3011 a b d f2 g t2 t9 w h4 h1 h0 c1 c0 h2 h3
  · exact d3013 a b f2 g t2 w c2 v3
  · exact d3014 a b d f2 g t2 t9 w h0 h1 h2 h3 h4 v3 c5 t
  · exact d3032 a b f2 g t2 w v3 c2
  · exact d3034 a b d f2 g t2 w c2
  · exact d3036 a b d f2 g t2 w c3
  · exact d3038 a b d f2 g t2 w c3


private theorem d2979 (a b d f2 g t2 w : Nat)
  (h0 : (b < w+g))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : ((b+(a+b+a)) ≤ t2))
  (h3 : (a+(b+(a+b+a)) ≤ f2))
  (h4 : (3*((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))+2*((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2)))) < 2*(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))) ∨ 3*(((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2)))) < 2*((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))
  (tree : Walk 3 .banBoth ⟨((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))), ((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))), ((((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))), ((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))), ((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t8,_,_,c2,_,_,t⟩ |
    ⟨t8,f8,c0,c1,_,_,_,_,t⟩ |
    ⟨t8,_,_,c2,_,_,_,t⟩ |
    ⟨t8,c0,c1,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d2981 a b d f2 g t2 w h1 h2 h0 c0 h4 h3
  · exact d2983 a b d f2 g t2 w h0 h1 c0 h2 h4 h3
  · have hh : Valid ⟨(((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))), (((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))+((((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))), (((((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))), (((((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))), (((((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))), .short⟩ := validOf (m := .banBoth) (n := 2) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2985 a b d f2 g t2 w h1 h0 u4 h2 h3 h4
  · exact d2987 a b d f2 g t2 w h1 h2 h3 h4 h0 c2
  · exact d2989 a b d f2 g t2 t8 w c0 h2 h4 h0 h3 h1 c1
  · exact d2991 a b d f2 g t2 w c2 h2 h3 h1 h4 h0
  · exact d2992 a b d f2 g t2 t8 w h0 h1 h2 h3 h4 c0 c1 t
  · exact d3003 a b d f2 g t2 w h0 h1 h2 h3 h4 t
  · exact d3040 a b d f2 g t2 w h2 c0 h4 h3 h1 h0
  · exact d3042 a b d f2 g t2 w h3 h1 h0 h2 c0 h4


private theorem d2978 (a b d f2 g t2 w : Nat)
  (h0 : (b < w+g))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : ((b+(a+b+a)) ≤ t2))
  (h3 : (a+(b+(a+b+a)) ≤ f2))
  (h4 : (3*((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))+2*((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2)))) < 2*(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))) ∨ 3*(((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2)))) < 2*((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))))
  (tree : Walk 4 .banBothV ⟨(((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))), (((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))), (((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))), (((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))), (((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))), .forced⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t7,c0,c1,_,_,_,t⟩ |
    ⟨t7,c0,_,_,_,_,c5,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · exact d2979 a b d f2 g t2 w h0 h1 h2 h3 h4 t
  · exact t
  · exact d3044 a b d f2 g t2 t7 w h3 h4 h1 c1 h0 h2 c0
  · exact d3046 a b d f2 g t2 t7 w h4 c0 h1 h3 h2 h0 c5
  · exact d3048 a b d f2 g t2 w c3
  · exact d3050 a b d f2 g t2 w c3


private theorem d2908 (a b d f2 g t2 w : Nat)
  (h0 : (b < w+g))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : ((b+(a+b+a)) ≤ t2))
  (h3 : (a+(b+(a+b+a)) ≤ f2))
  (h4 : (3*((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2))+f2+2*((((d+a))+t2)) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2)))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (tree : Walk 5 .banBoth ⟨((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))), ((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2)))), ((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2)))), ((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2)))), (((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2)))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t6,c0,c1,_,_,_,t⟩ |
    ⟨t6,f6,_,_,c2,_,_,_,t⟩ |
    ⟨t6,c0,_,_,_,_,c5,t⟩ |
    ⟨t6,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · have hh : Valid ⟨(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))), (((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))), (((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))), (((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))), ((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2910 a b d f2 g t2 w u4 h2 h1 h0 h4 h3
  · have hh : Valid ⟨(((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))), (((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))), (((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))), (((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))), ((((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2912 a b d f2 g t2 w h1 h2 h4 h3 h0 u4
  · exact d2914 a b d f2 g t2 w c0 h4 h2 h3 h1 h0
  · exact d2915 a b d f2 g t2 t6 w h0 h1 h2 h3 h4 c0 c1 t
  · exact d2971 a b d f2 g t2 w h2 h4 h0 c2 h3 h1
  · exact d2973 a b d f2 g t2 t6 w h2 h0 c5 h3 c0 h4 h1
  · exact d2975 a b d f2 g t2 w c2 h3 h2 h4 h1 h0
  · have hh : Valid ⟨(((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))), (((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))), (((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))), (((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))), (((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))), .long⟩ := validOf (m := .banBoth) (n := 4) t
    obtain ⟨_,_,_,u3,_,_,_,_⟩ := hh
    exact d2977 a b f2 g t2 w u3 c0
  · exact d2978 a b d f2 g t2 w h0 h1 h2 h3 c3 t
  · have hh : Valid ⟨(((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))), (((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))), (((((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))), (((((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))))+(((b+(b+(b+(a+b+a))+t2)))+(((b+(b+(a+b+a))+t2))))+((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))), (((((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))))), .long⟩ := validOf (m := .banBothV) (n := 4) t
    obtain ⟨_,_,_,u3,_,_,_,_⟩ := hh
    exact d3052 a b f2 g t2 w u3 c4


private theorem d2790 (a b d f2 g t2 w : Nat)
  (h0 : (b < w+g))
  (h1 : ((w+g+a) < (a+b+a)))
  (h2 : ((b+(a+b+a)) ≤ t2))
  (h3 : (a+(b+(a+b+a)) ≤ f2))
  (h4 : (3*((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2))+f2+2*((((d+a))+t2)) < 2*(((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))) ∨ 3*(((((w+g+a))+t2))+(b+(b+(b+(a+b+a))+t2)))+f2 < 2*(b+(b+(b+(a+b+a))+t2))))
  (tree : Walk 6 .banBoth ⟨(((b+(b+(a+b+a))+t2))), (((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))), (((((d+a))+t2))+(b+(b+(b+(a+b+a))+t2))), (((((w+g+a))+t2))+f2+(b+(b+(b+(a+b+a))+t2))), ((b+(b+(b+(a+b+a))+t2))), .forced⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t5,c0,c1,_,_,_,t⟩ |
    ⟨t5,c0,_,_,_,_,c5,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · exact d2791 a b d f2 g t2 w h0 h1 h2 h3 h4 t
  · exact d2908 a b d f2 g t2 w h0 h1 h2 h3 h4 t
  · exact d3054 a b d f2 g t2 t5 w h1 h2 h3 c0 h4 h0 c1
  · exact d3056 a b d f2 g t2 t5 w h4 c0 c5 h2 h3 h1 h0
  · exact d3058 a b d f2 g t2 w h3 c3 h0 h4 h1 h2
  · exact d3060 a b d f2 g t2 w h0 h3 c3 h4 h1 h2


private theorem d2732 (a b d f2 g t2 w : Nat)
  (h0 : (w < b))
  (h1 : (b < w+g))
  (h2 : (g < w))
  (h3 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h4 : ((w+g+a) < (a+b+a)))
  (h5 : ((b+(a+b+a)) ≤ t2))
  (h6 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h7 : (a+(b+(a+b+a)) ≤ f2))
  (h8 : (f2 ≤ a+t2))
  (tree : Walk 7 .banBoth ⟨((b+(b+(a+b+a))+t2)), (b+(b+(b+(a+b+a))+t2)), ((((d+a))+t2)), ((((w+g+a))+t2)), f2, .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t4,c0,_,_,_,_,c5,t⟩ |
    ⟨t4,c0,c1,_,_,_,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,c4,t⟩
  · have hh : Valid ⟨(((b+(b+(a+b+a))+t2))), (((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))), (((((d+a))+t2))), (((((w+g+a))+t2))), (f2+(b+(b+(b+(a+b+a))+t2))), .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2734 a b g t2 w h4 u4 h0 h1 h2
  · have hh : Valid ⟨((b+(b+(b+(a+b+a))+t2))), (((b+(b+(a+b+a))+t2))+(b+(b+(b+(a+b+a))+t2))), (((((d+a))+t2))), (((((w+g+a))+t2))), f2, .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2736 a b g t2 w h0 h2 h1 h4 u4
  · exact d2738 a b f2 g t2 t4 w c5 h0 c0 h8 h4 h2 h1
  · exact d2739 a b d f2 g t2 t4 w h0 h1 h2 h3 h4 h5 h6 h7 h8 c0 c1 t
  · exact d2790 a b d f2 g t2 w h1 h4 h5 h7 c3 t
  · exact d3062 a b d f2 g t2 w h4 h1 h5 c4 h7 c3


private theorem d2310 (a b d f2 g t2 w : Nat)
  (h0 : (0 < a))
  (h1 : (a < b))
  (h2 : (w < b))
  (h3 : (b < w+g))
  (h4 : (g < w))
  (h5 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h6 : ((w+g+a) < (a+b+a)))
  (h7 : ((b+(a+b+a)) ≤ t2))
  (h8 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (h9 : (a+(b+(a+b+a)) ≤ f2))
  (h10 : (f2 ≤ a+t2))
  (h11 : (b+f2 < ((w+g+a))+(b+(a+b+a))))
  (tree : Walk 8 .banBoth ⟨b, (b+(b+(a+b+a))+t2), (((d+a))+t2), (((w+g+a))+t2), f2, .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t3,c0,c1,_,_,_,t⟩ |
    ⟨t3,f3,c0,c1,_,_,_,_,t⟩ |
    ⟨t3,c0,c1,_,_,_,_,t⟩ |
    ⟨t3,c0,c1,_,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · exact d2311 a b d f2 g t2 w h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 t
  · exact d2587 a b d f2 g t2 w h2 h3 h4 h5 h6 h7 h8 h9 h10 t
  · exact d2732 a b d f2 g t2 w h2 h3 h4 h5 h6 h7 h8 h9 h10 t
  · exact d3064 a b d f2 g t2 t3 w h7 h5 h4 c1 h2 h6 h3 c0 h8 h10
  · exact d3066 a b d f2 g t2 t3 w h7 c0 h4 h2 h5 h10 h8 c1 h6 h3
  · exact d3068 a b d f2 g t2 t3 w c0 h10 h5 h2 h4 c1 h7 h6 h3
  · exact d3070 a b d f2 g t2 t3 w h10 c1 h7 c0 h6 h5 h4 h2 h3
  · have hh : Valid ⟨b, (b+(b+(b+(a+b+a))+t2)), ((((d+a))+t2)), ((((w+g+a))+t2)+f2), ((b+(b+(a+b+a))+t2)), .long⟩ := validOf (m := .banBoth) (n := 7) t
    obtain ⟨_,_,_,u3,_,_,_,_⟩ := hh
    exact d3072 a b d f2 g t2 w h3 h7 h9 u3 h6 c2
  · have hh : Valid ⟨((b+(b+(a+b+a))+t2)), (b+(b+(b+(a+b+a))+t2)+b), ((((d+a))+t2)+b), ((((w+g+a))+t2)+f2+b), b, .forced⟩ := validOf (m := .banBothV) (n := 7) t
    obtain ⟨_,_,_,u3,_,_,_,_⟩ := hh
    exact d3074 a b d f2 g t2 w h6 h9 h7 h3 u3 c3
  · have hh : Valid ⟨((b+(b+(a+b+a))+t2)), (b+(b+(b+(a+b+a))+t2)+b), ((((d+a))+t2)+b), ((((w+g+a))+t2)+f2+b), b, .long⟩ := validOf (m := .banBothV) (n := 7) t
    obtain ⟨_,_,_,u3,_,_,_,_⟩ := hh
    exact d3076 a b d f2 g t2 w h6 h9 h3 u3 h7 c3


private theorem d3079 (a b d g t2 w : Nat)
  (h0 : (w < b))
  (h1 : (b < w+g))
  (h2 : (g < w))
  (h3 : ((w+g+a) < (a+b+a)))
  (h4 : (b ≤ t2))
  (h5 : (3*((w+g+a))+t2+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*(((w+g+a))+t2) < 2*(b+(a+b+a)) ∨ 3*(((w+g+a))+t2)+2*((d+a)) < 2*(b+(b+(a+b+a))+a)))
  (tree : Walk 8 .banBothL ⟨((b+(a+b+a))), (b+(b+(a+b+a))+t2), (((d+a))+t2), (((w+g+a))+t2), a, .short⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,v5,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t3,c0,_,_,_,_,c5,t⟩ |
    ⟨t3,_,_,_,_,_,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · have hh : Valid ⟨(((b+(a+b+a)))), (((b+(a+b+a)))+(b+(b+(a+b+a))+t2)), ((((d+a))+t2)), ((((w+g+a))+t2)), (a+(b+(b+(a+b+a))+t2)), .long⟩ := validOf (m := .banBoth) (n := 7) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d3081 a b d g t2 w h0 u4 v5 h1 h2 h5 h3
  · have hh : Valid ⟨((b+(b+(a+b+a))+t2)), (((b+(a+b+a)))+(b+(b+(a+b+a))+t2)), ((((d+a))+t2)), ((((w+g+a))+t2)), a, .long⟩ := validOf (m := .banBoth) (n := 7) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d3083 a b d g t2 w h0 v5 h3 h5 u4 h1 h2
  · exact d3085 a b g t2 t3 w h1 v5 h0 c5 c0 h2
  · exact t
  · exact d3087 a b d g t2 w h1 h4 c3
  · exact d3089 a b d g t2 w h4 c3 h1


private theorem d3102 (a b d g t4 w : Nat)
  (h0 : (a < b))
  (h1 : (w < b))
  (h2 : (g < w))
  (h3 : ((((w+g+a))+a) < (b+(b+(a+b+a)))))
  (h4 : (b ≤ t4))
  (h5 : ((b+(b+(b+(a+b+a))))+t4 < ((((w+g+a))+a))+(((b+(a+b+a))))))
  (tree : Walk 6 .banBothL ⟨((b+(b+(b+(a+b+a))))), (b+(b+(b+(b+(a+b+a))))+t4), (((((d+a))))+t4), (((((w+g+a))+a))+t4), ((((b+(a+b+a))))+b+t4), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t5,_,_,_,_,c4,t⟩ |
    ⟨t5,f5,_,_,c2,_,_,_,t⟩ |
    ⟨t5,_,_,_,_,_,_,t⟩ |
    ⟨t5,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d3104 a b g t4 w h2 h1 h0 h5 h3 h4 c2
  · exact d3106 a b g t4 w h2 h1 h4 c2 h0 h3 h5
  · exact d3108 a b g t4 w h2 h0 h5 h1 h4 c0
  · exact d3110 a b g t4 w h2 h4 h0 h3 h5 h1 c4
  · exact d3112 a b g t4 w h1 h2 h5 h0 c2 h4
  · exact t
  · exact t
  · exact d3114 a b g t4 w c0 h5 h0 h4 h2 h1
  · exact d3116 a b g t4 w h3 c1
  · exact d3118 a b g t4 w h3 c1


private theorem d3091 (a b d g w : Nat)
  (h0 : (a < b))
  (h1 : (w < b))
  (h2 : (g < w))
  (h3 : (3*((w+g+a))+a+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*((w+g+a))+a < 2*(b+(a+b+a))))
  (h4 : ((((w+g+a))+a) < (b+(b+(a+b+a)))))
  (tree : Walk 7 .banBoth ⟨b, (b+(b+(b+(a+b+a)))), ((((d+a)))), ((((w+g+a))+a)), (((b+(a+b+a)))), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,v4,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t4,c0,c1,_,_,_,t⟩ |
    ⟨t4,f4,_,_,c2,_,_,_,t⟩ |
    ⟨t4,c0,_,_,_,_,c5,t⟩ |
    ⟨t4,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · have hh : Valid ⟨b, (b+(b+(b+(b+(a+b+a))))), (((((d+a))))), (((((w+g+a))+a))), ((((b+(a+b+a))))), .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d3093 a b d g w h0 h1 u4 h3 h2
  · have hh : Valid ⟨((b+(b+(b+(a+b+a))))), (b+(b+(b+(b+(a+b+a))))), (((((d+a))))), (((((w+g+a))+a))), ((((b+(a+b+a))))+b), .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d3095 a b d g w h3 h1 u4 h2 h0
  · exact d3097 a b g w h4 c0
  · exact d3099 a b d g t4 w c0 h2 v4 c1 h1 h0
  · exact d3101 a b g w h4 c2
  · exact d3102 a b d g t4 w h0 h1 h2 h4 c0 c5 t
  · exact d3120 a b g w h4 c2
  · exact d3122 a b g w h4 c0
  · exact d3124 a b g w c1 h1 h2
  · exact d3126 a b g w h4 c4


private theorem d3127 (a b d g w : Nat)
  (h0 : (a < b))
  (h1 : (w < b))
  (h2 : (g < w))
  (h3 : ((((w+g+a))+a) < (b+(b+(a+b+a)))))
  (tree : Walk 7 .banBoth ⟨((b+(b+(a+b+a)))), (b+(b+(b+(a+b+a)))), ((((d+a)))), ((((w+g+a))+a)), (((b+(a+b+a)))+b), .long⟩) : False := by
  obtain ⟨⟨_,_,_,v3,v4,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,c2,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,t⟩ |
    ⟨t4,_,_,_,_,c4,t⟩ |
    ⟨t4,f4,_,_,c2,_,_,_,t⟩ |
    ⟨t4,_,_,_,_,c4,_,t⟩ |
    ⟨t4,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · exact d3129 a b g w h3 c2 v3
  · exact d3131 a b g w h3 c2 v3
  · exact d3133 a b g w h2 v4 h1 h0 c0
  · exact d3135 a b g w v3 h3 c4
  · exact d3137 a b g w v4 c2 h2 h0 h1
  · exact d3139 a b g w c4 v3 h3
  · exact d3141 a b g w h0 c2 v4 h1 h2
  · exact d3143 a b g w h1 h2 c0 v4 h0
  · exact d3145 a b g w h3 c1
  · exact d3147 a b g w c1 h3


private theorem d3154 (a b d g t3 w : Nat)
  (h0 : (0 < a))
  (h1 : (a < b))
  (h2 : (w < b))
  (h3 : (b < w+g))
  (h4 : (g < w))
  (h5 : ((((w+g+a))+a) < (b+(b+(a+b+a)))))
  (h6 : ((b+(b+(a+b+a)))+t3 < (((w+g+a))+a)+((b+(a+b+a)))))
  (tree : Walk 7 .banBothL ⟨((b+(b+(a+b+a)))), (b+(b+(b+(a+b+a)))+t3), ((((d+a)))+t3), ((((w+g+a))+a)+t3), (((b+(a+b+a)))+b+t3), .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t4,c0,c1,_,_,c4,t⟩ |
    ⟨t4,f4,_,_,c2,_,_,_,t⟩ |
    ⟨t4,_,_,_,_,_,_,t⟩ |
    ⟨t4,_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,c1,_,_,_,t⟩
  · have hh : Valid ⟨(((b+(b+(a+b+a))))), (((b+(b+(a+b+a))))+(b+(b+(b+(a+b+a)))+t3)), (((((d+a)))+t3)), (((((w+g+a))+a)+t3)), ((((b+(a+b+a)))+b+t3)), .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d3156 a b g t3 w h4 u4 h6 h2 h1
  · have hh : Valid ⟨((b+(b+(b+(a+b+a)))+t3)), (((b+(b+(a+b+a))))+(b+(b+(b+(a+b+a)))+t3)), (((((d+a)))+t3)), (((((w+g+a))+a)+t3)), ((((b+(a+b+a)))+b+t3)+((b+(b+(a+b+a))))), .long⟩ := validOf (m := .banBoth) (n := 6) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d3158 a b g t3 w h1 h4 u4 h2 h6
  · exact d3160 a b g t3 w h4 h3 c0 h0 h2
  · exact d3162 a b d g t3 t4 w c1 h4 c0 c4 h5 h6 h2 h1
  · exact d3164 a b g t3 w h4 h2 h0 c2 h3
  · exact t
  · exact t
  · exact d3166 a b g t3 w h0 h3 h4 h2 c0
  · exact d3168 a b g t3 w c1 h5
  · exact d3170 a b g t3 w h5 c1


private theorem d3090 (a b d g w : Nat)
  (h0 : (0 < a))
  (h1 : (a < b))
  (h2 : (w < b))
  (h3 : (b < w+g))
  (h4 : (g < w))
  (h5 : ((w+g+a) < (a+b+a)))
  (h6 : (3*((w+g+a))+a+2*((d+a)) < 2*(b+(b+(a+b+a))) ∨ 3*((w+g+a))+a < 2*(b+(a+b+a))))
  (tree : Walk 8 .banBoth ⟨b, (b+(b+(a+b+a))), (((d+a))), (((w+g+a))+a), ((b+(a+b+a))), .long⟩) : False := by
  obtain ⟨⟨v0,_,_,v3,v4,_,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t3,c0,c1,_,_,_,t⟩ |
    ⟨t3,f3,_,_,c2,_,_,_,t⟩ |
    ⟨t3,_,_,_,_,_,c5,t⟩ |
    ⟨t3,_,_,c2,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,c1,_,_,t⟩ |
    ⟨_,_,_,_,c4,t⟩
  · exact d3091 a b d g w h1 h2 h4 h6 v3 t
  · exact d3127 a b d g w h1 h2 h4 v3 t
  · exact d3149 a b g w c0 v3
  · exact d3151 a b d g t3 w v0 c1 c0 h3 v4 h5
  · exact d3153 a b g w c2 v3
  · exact d3154 a b d g t3 w h0 h1 h2 h3 h4 v3 c5 t
  · exact d3172 a b g w v3 c2
  · exact d3174 a b g w v3 c0
  · exact d3176 a b g w h4 h2 c1
  · exact d3178 a b g w c4 v3


private theorem d2301 (a b d g w : Nat)
  (h0 : (a < b))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : (g < w))
  (h4 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (h5 : ((w+g+a) < (a+b+a)))
  (tree : Walk 9 .banBoth ⟨b, (b+(a+b+a)), ((d+a)), ((w+g+a)), a, .long⟩) : False := by
  obtain ⟨⟨_,_,_,_,_,v5,_,_⟩,next⟩ := tree
  rcases next with
    ⟨c0,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨_,t⟩ |
    ⟨t2,_,_,c2,_,_,t⟩ |
    ⟨t2,f2,c0,c1,_,c3,c4,c5,t⟩ |
    ⟨t2,_,_,c2,_,_,_,t⟩ |
    ⟨t2,c0,c1,_,t⟩ |
    ⟨_,_,c2,t⟩ |
    ⟨c0,_,_,_,t⟩ |
    ⟨c0,_,_,_,_,t⟩
  · exact d2303 a b g w c0 h3 h1
  · exact d2305 a b g w h1 c0 h3
  · have hh : Valid ⟨((b+(a+b+a))), (b+(b+(a+b+a))), (((d+a))), (((w+g+a))), a, .short⟩ := validOf (m := .banBoth) (n := 8) t
    obtain ⟨_,_,_,_,u4,_,_,_⟩ := hh
    exact d2307 a b d g w v5 h4 h1 u4 h3 h0
  · exact d2309 a b g w c2 h1 h3
  · exact d2310 a b d f2 g t2 w v5 h0 h1 h2 h3 h4 h5 c0 c1 c3 c4 c5 t
  · exact d3078 a b g w h3 h1 c2
  · exact d3079 a b d g t2 w h1 h2 h3 h5 c0 c1 t
  · exact d3090 a b d g w v5 h0 h1 h2 h3 h5 c2 t
  · exact d3180 a b g w h3 c0 h1
  · exact d3182 a b g w h1 c0 h3


private theorem d2300 (a b d g w : Nat)
  (h0 : (a < b))
  (h1 : (w < b))
  (h2 : (b < w+g))
  (h3 : (g < w))
  (h4 : (3*w+a+g+2*d < 2*(a+b) ∨ 3*(w+a)+g < 2*b))
  (tree : Walk 10 .banBothV ⟨b, (a+b+a), (d+a), (w+g+a), a, .forced⟩) : False := by
  obtain ⟨⟨_,_,_,v3,_,v5,_,_⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨t1,c0,c1,_,_,_,t⟩ |
    ⟨t1,c0,_,_,_,_,c5,t⟩ |
    ⟨_,_,_,c3,t⟩ |
    ⟨_,_,_,c3,_,t⟩
  · exact d2301 a b d g w h0 h1 h2 h3 h4 v3 t
  · exact t
  · exact d3184 a b d g t1 w h1 h2 c1 v3 v5 h3 c0
  · exact d3186 a b g t1 w h1 c5 c0 h3
  · exact d3188 a b d g w c3 h2 v3
  · exact d3190 a b d g w h2 c3 v3


theorem three1 (a b d g w : Nat)

  (tree : Walk 11 .three ⟨a, b, d, w, g, .long⟩) : False := by
  obtain ⟨⟨v0,v1,_,v3,_,_,v6,v7⟩,next⟩ := tree
  rcases next with
    ⟨_,_,_,t⟩ |
    ⟨c0,_,_,t⟩ |
    ⟨c0,t⟩ |
    ⟨t0,_,_,_,_,_,t⟩ |
    ⟨t0,f0,_,_,_,_,_,_,t⟩ |
    ⟨t0,c0,_,_,_,_,c5,t⟩ |
    ⟨t0,c0,c1,c2,t⟩ |
    ⟨_,_,_,t⟩ |
    ⟨c0,c1,_,c3,t⟩ |
    ⟨c0,_,_,c3,c4,t⟩
  · exact t
  · exact d1 a b d g w v0 v3 c0 t
  · exact d272 a b d g w v0 v3 c0 t
  · exact t
  · exact t
  · exact d720 a b d g t0 w v0 v3 v6 v7 c0 c5 t
  · exact d1096 a b d g t0 w v0 v3 c0 c1 c2 t
  · exact t
  · exact d2300 a b d g w v1 v3 c0 c1 c3 t
  · have hh : Valid ⟨b, (a+b+a), (d+a), (w+g+a), a, .long⟩ := validOf (m := .banBothV) (n := 10) t
    obtain ⟨_,_,_,u3,_,_,_,_⟩ := hh
    exact d3192 a b d g w c4 u3 c0 c3
end Five.Cuts
