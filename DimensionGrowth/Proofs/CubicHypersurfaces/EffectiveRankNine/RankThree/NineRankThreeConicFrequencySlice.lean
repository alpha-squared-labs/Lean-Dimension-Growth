/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicFlatLine
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointEndpointChart
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree

/-! At a fixed scalar, displacement and binary centre slope the two
flat-phase equations give a four-dimensional frequency fibre. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
variable {K : Type} [Field K] [IsAlgClosed K]

private theorem differenceSpace_dimension {n d : ℕ} (S : Set (Vec K n)) (E : Submodule K (Vec K n))
    (dim : finrank K E≤d) (on : ∀ x∈S,∀ y∈S,x-y∈E) : dimAtMost S d := by
  rcases S.eq_empty_or_nonempty with emp|⟨y,hy⟩
  · exact Or.inl emp
  have bound : dimAtMost (E : Set (Vec K n)) d := Or.inr ⟨_,subspace_affineDim E,by exact_mod_cast dim⟩
  apply dimAtMost_subset (T:={x : Vec K n | x+ -y∈E}) _ (midpointTranslated_dimension (E : Set _) (-y) bound)
  intro x hx
  change x+ -y∈E
  simpa only [sub_eq_add_neg] using on x hx y hy

theorem nineRankThree_conicFrequencySlice (R : Submodule K (Vec K 6)) (rk : finrank K R=3)
    (Z : Dual K (Vec K 6)) (active : ∃ x∈R,Z x≠0) (L : Dual K (Vec K 3)) (nonzero : L≠0)
    (s : K) (ns : s≠0) (a : Vec K 6) (b : K) (g : Vec K 6 → K) (S : Set (Vec K (6+3)))
    {j : ℕ} (cx : complexity S j)
    (on : ∀ x∈S,s • front (n:=3) x+a∈R ∧ Z (s • front (n:=3) x+a)=b ∧ L (back (m:=6) x)=g (front (n:=3) x)) :
    dimAtMost S 4 := by
  let W := R⊓Z.ker
  have leW : W≤R := inf_le_left
  have dim : finrank K W≤2 := by
    obtain ⟨x,hx,live⟩ := active
    have lt : W<R := lt_of_le_of_ne leW (fun eq ↦ live ((eq ▸ hx : x∈W).2))
    have lt' := Submodule.finrank_lt_finrank_of_lt lt
    omega
  let Y := {v : Vec K 6 | s • v+a∈R ∧ Z (s • v+a)=b}
  have yd : dimAtMost Y 2 := differenceSpace_dimension Y W dim (by
    intro x hx y hy
    have eq : s • (x-y)=(s • x+a)-(s • y+a) := by rw [smul_sub];abel
    have mem : s • (x-y)∈W := by
      rw [eq]
      exact ⟨R.sub_mem hx.1 hy.1,LinearMap.mem_ker.mpr (by rw [map_sub,hx.2,hy.2,sub_self])⟩
    simpa only [smul_smul,inv_mul_cancel₀ ns,one_smul] using W.smul_mem s⁻¹ mem)
  have kd := L.finrank_ker_add_one_of_ne_zero nonzero
  rw [Module.finrank_fin_fun] at kd
  apply incidence_dimension_over_head (m:=6) (n:=3) (a:=2) (d:=2) S cx Y yd
  · intro x hx
    exact ⟨(on x hx).1,(on x hx).2.1⟩
  intro v
  apply differenceSpace_dimension _ L.ker (by omega)
  intro x hx y hy
  have val (p : Vec K 3) (mem : Fin.append v p∈S) : L p=g v := by
    simpa only [show back (m:=6) (Fin.append v p)=p from funext (Fin.append_right v p),
      show front (n:=3) (Fin.append v p)=v from funext (Fin.append_left v p)] using (on _ mem).2.2
  exact LinearMap.mem_ker.mpr (by rw [map_sub,val x hx,val y hy,sub_self])

end DimensionGrowth
