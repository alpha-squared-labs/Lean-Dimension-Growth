/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourOpenCharts
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourOpenCharts
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank

/-! At a direction with vanishing linear ray coefficient the original
normal frequency is in a hyperplane. For a nonzero tangent frequency,
its pairing with the displacement gives a second independent equation. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.NineRankFour
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]

omit [NeZero (2:k)] in
private theorem displacements (v : Vec k 6) (nv : v≠0) (a : k) :
    dimAtMost {d : Vec k 6 | dot v d+a=0} 5 := by
  let P := functionalPolynomial (dotProductEquiv k (Fin 6) v)+C a
  have ev (d : Vec k 6) : eval d P=dot v d+a := by rw [show P=_ from rfl,map_add,eval_functionalPolynomial,eval_C];rfl
  obtain ⟨i,ni⟩ := Function.ne_iff.mp nv
  have nz : P≠0 := by
    intro z
    have first := ev 0;have second := ev (Pi.single i 1)
    rw [z,map_zero] at first second
    change 0=v ⬝ᵥ (0:Vec k 6)+a at first;change 0=v ⬝ᵥ Pi.single i (1:k)+a at second
    rw [dotProduct_zero,zero_add] at first;rw [dotProduct_single_one,←first,add_zero] at second;exact ni second.symm
  exact dimAtMost_subset (fun d hd ↦ (ev d).trans hd) (hypersurface_dimAtMost (d:=5) nz)

private theorem concat {m n : ℕ} (x : Vec k (m+n)) : Fin.append (front (n:=n) x) (back (m:=m) x)=x := Fin.append_castAdd_natAdd

theorem silentIncidence (M : Mat k 6) (sym : M.IsSymm) (rk : M.rank=4) (P : Poly k 6)
    (ev : ∀ x : Vec k 6,eval (M*ᵥx) P=quad M x) (W : Submodule k (Vec k 3)) (rW : finrank k W≤1)
    (q : Vec k 3) (first : q 0=1) (m : Vec k 6) (U : Chart k (3+(6+(3+6)))) {b : ℕ} (ub : U.bounded b)
    (on : ∀ (p : Vec k 3) (v : Vec k 6) (l : Vec k 3) (d : Vec k 6),Fin.append p (Fin.append v (Fin.append l d))∈U.carrier →
      p∈W ∧ v∈M.mulVecLin.range ∧ eval v P=0 ∧ 2*dot l q-dot m v=0 ∧ dot v d+dot l p=0) :
    dimAtMost U.carrier 11 := by
  let J (i : Fin 6) : Poly k 18 := X ((i.castAdd 9).natAdd 3)
  apply stratifiedChart U ub J (by intro i;simp [J])
  intro V e vb sub s mode
  have dimW : dimAtMost (W:Set (Vec k 3)) 1 := dimAtMost_of_affineDim_le _ (by rw [subspace_affineDim];exact_mod_cast rW)
  have enter (p : Vec k 3) (v : Vec k 6) (l : Vec k 3) (d : Vec k 6) (hp : Fin.append p (Fin.append v (Fin.append l d))∈V.carrier) := on p v l d (sub hp)
  have split (p : Vec k 3) (v : Vec k 6) (t : Vec k 9) (h : Fin.append p (Fin.append v t)∈V.carrier) : if s then v≠0 else v=0 := by
    have cond := mode _ h
    have eq : (fun i ↦ eval (Fin.append p (Fin.append v t)) (J i))=v := by funext i;simp only [J,eval_X,Fin.append_left,Fin.append_right]
    rwa [eq] at cond
  apply incidence_dimension_over_head (m:=3) (n:=6+(3+6)) (a:=1) (d:=10) V.carrier (Chart.complexity_carrier vb) W dimW
  · intro z hz
    let p := front (n:=15) z;let t := back (m:=3) z;let v := front (n:=9) t;let a := back (m:=6) t
    exact (enter p v (front (n:=6) a) (back (m:=3) a) (by rw [concat,show Fin.append v a=t from concat t,show Fin.append p t=z from concat z];exact hz)).1
  intro p
  let S := {t : Vec k (6+(3+6)) | Fin.append p t∈V.carrier}
  have cx : complexity S (18+e+1) := (Chart.complexity_carrier vb).fibre p
  cases s
  · have small : dimAtMost S 9 := by
      apply incidence_dimension_over_head (m:=6) (n:=9) (a:=0) (d:=9) S cx {0} (dimAtMost_zero_of_finite (Set.finite_singleton _))
      · intro t ht;exact split p (front t) (back t) (by rw [concat];exact ht)
      · intro _;exact dimAtMost_subset (Set.subset_univ _) (dimAtMost_of_affineDim_le _ (affineDim_univ 9).le)
    exact dimAtMost_of_affineDim_le _ ((affineDim_le_of_dimAtMost (d:=9) small).trans (by norm_num))
  · apply incidence_dimension_over_head (m:=6) (n:=3+6) (a:=3) (d:=7) S cx _ (dualCone_dimension M sym rk P ev)
    · intro t ht
      let v := front (n:=9) t;let a := back (m:=6) t
      have pf := enter p v (front (n:=6) a) (back (m:=3) a) (by rw [concat,show Fin.append v a=t from concat t];exact ht)
      exact ⟨pf.2.1,pf.2.2.1⟩
    intro v
    let T := {t : Vec k (3+6) | Fin.append v t∈S}
    have ct : complexity T (18+e+1) := cx.fibre v
    by_cases empty : T=∅
    · exact Or.inl empty
    obtain ⟨t,ht⟩ := Set.nonempty_iff_ne_empty.mpr empty
    have nv : v≠0 := split p v t ht
    apply incidence_dimension_over_head (m:=3) (n:=6) (a:=2) (d:=5) T ct _ (frequencyHyperplane q (first ▸ one_ne_zero) (-dot m v/2))
    · intro t ht
      have eq := (enter p v (front (n:=6) t) (back (m:=3) t) (by rw [concat];exact ht)).2.2.2.1
      change -dot m v/2+dot (front (n:=6) t) q=0
      field_simp [NeZero.ne (2:k)];linear_combination eq
    · intro l;apply dimAtMost_subset (d:=5) _ (displacements v nv (dot l p))
      intro d hd;exact (enter p v l d hd).2.2.2.2

end DimensionGrowth.NineRankFour
