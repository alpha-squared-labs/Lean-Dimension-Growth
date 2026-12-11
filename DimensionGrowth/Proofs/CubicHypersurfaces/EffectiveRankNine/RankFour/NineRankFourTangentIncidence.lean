/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourDualQuadric
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannIncidence

/-! Over a nonzero marked displacement coordinate, the shifted
tangent gradient ranges over the full rank-four image. The totally
isotropic tangent pairs then have dimension at most seven in twelve
coordinates. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.NineRankFour
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]

theorem translatedDual_dimension (M : Mat k 6) (sym : M.IsSymm) (rk : M.rank=4)
    (P : Poly k 6) (ev : ∀ x : Vec k 6,eval (M*ᵥx) P=quad M x)
    (s : k) (ns : s≠0) (offset : Vec k 6) (inside : offset∈M.mulVecLin.range) :
    dimAtMost {x : Vec k 6 | eval (s • (M*ᵥx)+offset) P=0} 5 := by
  let R (i : Fin 6) := C (offset i)+functionalPolynomial
    ((LinearMap.proj (R:=k) (φ:=fun _ : Fin 6 ↦ k) i).comp (s • M.mulVecLin))
  let f := aeval R P
  have value (x : Vec k 6) : eval x f=eval (s • (M*ᵥx)+offset) P := by
    change aeval x (aeval R P)=_
    rw [comp_aeval_apply]
    have eq : (fun i ↦ aeval x (R i))=s • (M*ᵥx)+offset := by
      funext i
      change eval x (R i)=_
      rw [show R i=_ from rfl,map_add,eval_C,eval_functionalPolynomial]
      exact add_comm .. 
    rw [eq];rfl
  obtain ⟨w,hw,live⟩ := dualSubspace_proper M sym rk P ev M.mulVecLin.range le_rfl
    (by rw [finrank_range_mulVecLin,rk];decide)
  obtain ⟨x,hx⟩ := M.mulVecLin.range.smul_mem s⁻¹ (M.mulVecLin.range.sub_mem hw inside)
  have point : s • (M*ᵥx)+offset=w := by
    change M*ᵥx=s⁻¹ • (w-offset) at hx
    rw [hx,smul_smul,mul_inv_cancel₀ ns,one_smul,sub_add_cancel]
  have nz : f≠0 := fun z ↦ live (point ▸ (value x).symm.trans (z ▸ map_zero _))
  apply dimAtMost_subset (d:=5) (T:={x : Vec k 6 | eval x f=0}) _ (hypersurface_dimAtMost (d:=5) nz)
  intro x hx; exact (value x).trans hx

theorem nonzeroTangentPairs (M : Mat k 6) (sym : M.IsSymm) (rk : M.rank=4)
    (P : Poly k 6) (ev : ∀ x : Vec k 6,eval (M*ᵥx) P=quad M x)
    (s : k) (ns : s≠0) (offset : Vec k 6) (inside : offset∈M.mulVecLin.range)
    (Z : Set (Vec k (6+6))) {b : ℕ} (cx : complexity Z b)
    (on : ∀ z∈Z, let d := front (n:=6) z; let v := back (m:=6) z
      let G := s • (M*ᵥd)+offset
      G≠0 ∧ eval G P=0 ∧ v∈M.mulVecLin.range ∧ eval v P=0 ∧ ∀ g : Vec k 6,M*ᵥg=G → dot g v=0) :
    dimAtMost Z 7 := by
  let G (d : Vec k 6) := s • (M*ᵥd)+offset
  apply incidence_dimension_over_head (m:=6) (n:=6) (a:=5) (d:=2) Z cx _
    (translatedDual_dimension M sym rk P ev s ns offset inside) (fun z hz ↦ (on z hz).2.1)
  intro d
  by_cases nz : G d=0
  · apply Or.inl
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have gone := (on (Fin.append d v) hv).1
    exact gone ((congrArg G (funext (Fin.append_left d v))).trans nz)
  obtain ⟨g,hg⟩ := M.mulVecLin.range.add_mem (M.mulVecLin.range.smul_mem s (show M*ᵥd∈M.mulVecLin.range from ⟨d,rfl⟩)) inside
  change M*ᵥg=G d at hg
  apply dimAtMost_subset (d:=2) _ (dualPolar_dimension M sym rk P ev g (hg.trans_ne nz))
  intro v hv
  have set := on (Fin.append d v) hv
  rw [show front (n:=6) (Fin.append d v)=d from funext (Fin.append_left d v),
    show back (m:=6) (Fin.append d v)=v from funext (Fin.append_right d v)] at set
  exact ⟨set.2.2.1,set.2.2.2.2 g hg,set.2.2.2.1⟩

omit [NeZero (2:k)] in
theorem zeroTangentPairs (M : Mat k 6) (rk : M.rank=4) (s : k) (ns : s≠0) (offset : Vec k 6)
    (Z : Set (Vec k (6+6))) {b : ℕ} (cx : complexity Z b) (on : ∀ z∈Z,
      s • (M*ᵥfront (n:=6) z)+offset=0 ∧ back (m:=6) z∈M.mulVecLin.range) : dimAtMost Z 6 := by
  let base := {d : Vec k 6 | M.mulVecLin d=s⁻¹ • (-offset)}
  have kd := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,rk,finrank_fin_fun] at kd
  have ker : finrank k M.mulVecLin.ker=2 := Nat.add_left_cancel (show 4+finrank k M.mulVecLin.ker=4+2 from kd)
  have cap := affineLinearFibre_dimension M.mulVecLin (s⁻¹ • (-offset))
  rw [ker] at cap
  apply incidence_dimension_over_head (m:=6) (n:=6) (a:=2) (d:=4) Z cx base cap
  · intro z hz
    have eq := eq_neg_of_add_eq_zero_left (on z hz).1
    exact (inv_smul_smul₀ ns (M*ᵥfront (n:=6) z)).symm.trans (congrArg (s⁻¹ • ·) eq)
  · intro d
    apply dimAtMost_subset (d:=4) (T:=(M.mulVecLin.range:Set (Vec k 6)))
    · intro v hv
      change v∈M.mulVecLin.range
      have mem := (on _ hv).2
      rwa [show back (m:=6) (Fin.append d v)=v from funext (Fin.append_right d v)] at mem
    · exact dimAtMost_of_affineDim_le _ (by rw [subspace_affineDim,finrank_range_mulVecLin,rk])

end DimensionGrowth.NineRankFour
