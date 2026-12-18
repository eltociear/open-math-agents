import OMAStatements.S_mo_452799

namespace OMA.P_mo_452799
open OMA.S_mo_452799

def c1 : Configuration :=
  [(0, [(0, 101), (1, 1), (2, 1), (3, 1)]), (1, [(0, 102), (1, 0), (2, 0), (3, 0)]),
   (101, [(1, 102), (2, 102), (3, 102), (4, 0)]), (102, [(1, 101), (2, 101), (3, 101), (4, 1)])]

def c2 : Configuration :=
  [(1, [(0, 102), (1, 167), (2, 5), (3, 165)]), (5, [(0, 102), (1, 167), (3, 165), (4, 1)]),
   (102, [(1, 167), (2, 5), (3, 165), (4, 1)]), (165, [(0, 102), (1, 167), (2, 5), (4, 1)]),
   (167, [(0, 102), (2, 5), (3, 165), (4, 1)])]

def c3 : Configuration :=
  [(5, [(0, 8), (1, 167), (3, 165), (4, 8)]), (8, [(0, 5), (1, 219), (3, 217), (4, 5)]),
   (165, [(0, 217), (1, 167), (2, 5), (4, 217)]), (167, [(0, 219), (2, 5), (3, 165), (4, 219)]),
   (217, [(0, 165), (1, 219), (2, 8), (4, 165)]), (219, [(0, 167), (2, 8), (3, 217), (4, 167)])]

def c4 : Configuration :=
  [(5, [(0, 8), (1, 11), (3, 11), (4, 8)]), (8, [(0, 5), (1, 219), (3, 217), (4, 5)]),
   (11, [(0, 347), (1, 5), (3, 5), (4, 345)]), (217, [(0, 347), (1, 219), (2, 8), (4, 345)]),
   (219, [(0, 347), (2, 8), (3, 217), (4, 345)]), (345, [(0, 347), (1, 219), (2, 11), (3, 217)]),
   (347, [(1, 219), (2, 11), (3, 217), (4, 345)])]

def c5 : Configuration :=
  [(5, [(0, 8), (1, 11), (3, 11), (4, 8)]), (8, [(0, 5), (1, 13), (3, 13), (4, 5)]),
   (11, [(0, 347), (1, 5), (3, 5), (4, 13)]), (13, [(0, 506), (1, 8), (3, 8), (4, 11)]),
   (347, [(1, 506), (2, 11), (3, 506), (4, 506)]), (506, [(1, 347), (2, 13), (3, 347), (4, 347)])]

theorem m1 : Move initial c1 := Move.insert (a := 1) (b := 2) (c := 3) (x := 4) (i := 0) (j := 1)
  (k := 101) (l := 102) (by decide +kernel)
theorem m2 : Move c1 c2 := Move.flip (a := 1) (b := 2) (c := 3) (d := 0) (e := 4) (i := 0) (j := 101)
  (k := 165) (l := 5) (m := 167) (by decide +kernel)
theorem m3 : Move c2 c3 := Move.flip (a := 1) (b := 2) (c := 3) (d := 0) (e := 4) (i := 1) (j := 102)
  (k := 217) (l := 8) (m := 219) (by decide +kernel)
theorem m4 : Move c3 c4 := Move.flip (a := 0) (b := 2) (c := 4) (d := 1) (e := 3) (i := 165) (j := 167)
  (k := 345) (l := 11) (m := 347) (by decide +kernel)
theorem m5 : Move c4 c5 := Move.unflip (a := 1) (b := 3) (c := 4) (d := 0) (e := 2) (i := 13) (j := 506)
  (k := 345) (l := 217) (m := 219) (by decide +kernel)
theorem m6 : Move c5 target := Move.remove (a := 1) (b := 3) (c := 4) (x := 2) (i := 11) (j := 13)
  (k := 347) (l := 506) (by decide +kernel)

end OMA.P_mo_452799

open OMA.P_mo_452799 in
/-- Explicit six-move path: one 0-2 insertion, three 2-3 moves, one 3-2 move, one 0-2 removal. -/
theorem OMA.solution : type_of% @OMA.S_mo_452799.main :=
  Relation.ReflTransGen.head m1 <| Relation.ReflTransGen.head m2 <|
    Relation.ReflTransGen.head m3 <| Relation.ReflTransGen.head m4 <|
    Relation.ReflTransGen.head m5 <| Relation.ReflTransGen.single m6
