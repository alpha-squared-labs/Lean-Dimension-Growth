/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarSingularProjectionGeometry
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.GeometricSixPlanePair
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPresentation
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineSingularPlanes

/-! The marked planes are the entire geometric family of singular
six-planes, including when the two planes descend individually. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [NeZero (2:Alg k)]

/-- Two distinct singular six-planes of the marked endpoint exhaust its
singular six-planes over the algebraic closure. -/
theorem sixPolar_singularPlanes_eq_pair (E : Endpoint k 10 6 4) (indep : LinearIndependent (Alg k) E.H)
    (gen : (endpointNormalForms E indep).genericallyFinite)
    (V : Submodule (Alg k) (Vec (Alg k) 10)) (sv : (V:Set _)⊆singularCone (geometric E.F))
    (ri : finrank (Alg k) (geometricEndpointFreePlane E⊓V : Submodule (Alg k) _)=5)
    (rd : finrank (Alg k) (geometricEndpointFreePlane E⊔V : Submodule (Alg k) _)=7) :
    {W : Submodule (Alg k) (Vec (Alg k) 10) | finrank (Alg k) W=6 ∧ (W:Set _)⊆singularCone (geometric E.F)}=
      {geometricEndpointFreePlane E,V} := by
  classical
  let K := Alg k
  let U := geometricEndpointFreePlane E
  let D := U⊔V
  let M := endpointNormalForms E indep
  let N := endpointNormalProjection E
  have ru : finrank K U=6 := endpointFramePlane_finrank E.frame
  change finrank K D=7 at rd
  change finrank K (U⊓V : Submodule K _)=5 at ri
  have ranks := Submodule.finrank_sup_add_finrank_inf_eq U V
  change finrank K D+finrank K (U⊓V : Submodule K _)=finrank K U+finrank K V at ranks
  have rv : finrank K V=6 := by omega
  have different : U≠V := by
    intro eq
    change finrank K (U⊔V : Submodule K _)=7 at rd
    rw [←eq,sup_idem,ru] at rd
    contradiction
  have su : (U:Set _)⊆singularCone (geometric E.F) := fun u hu ↦
    M.singular_of_normalZero E.frame.toLinearMap E.eqn u hu
  let Z := V.map N
  have nz : Z≠⊥ := by
    intro eq
    have sub : V≤U := by
      intro v hv
      change N v=0
      have h : N v∈Z := ⟨v,hv,rfl⟩
      simpa only [eq,Submodule.mem_bot] using h
    exact different (Submodule.eq_of_le_of_finrank_le sub (ru.trans rv.symm).le).symm
  have pos : 1≤finrank K Z := Submodule.one_le_finrank_iff.mpr nz
  have contained (W : Submodule K (Vec K 10)) (rw : finrank K W=6)
      (sw : (W:Set _)⊆singularCone (geometric E.F)) : W≤D := by
    let Y := W.map N
    have bound : finrank K (Z⊔Y : Submodule K _)≤1 := sixPolar_singularProjections E indep V W rv rw sv sw
    have same : Z=Z⊔Y := Submodule.eq_of_le_of_finrank_le le_sup_left (bound.trans pos)
    have sub : Y≤Z := same ▸ le_sup_right
    intro w hw
    obtain ⟨v,hv,eqv⟩ := sub (show N w∈Y from ⟨w,hw,rfl⟩)
    have wu : w-v∈U := show N (w-v)=0 by rw [map_sub,eqv,sub_self]
    exact Submodule.mem_sup.mpr ⟨w-v,wu,v,hv,sub_add_cancel ..⟩
  have model : M.hasModel (geometric E.F) := ⟨E.frame.toLinearMap,E.frame.surjective,E.eqn⟩
  have dimension : affineDim (singularCone (geometric E.F))=(6:ℕ) := by
    rcases M.base.finite_or_infinite with fin|inf
    · exact (M.finiteBase_singularPlanes model gen fin (by decide)).1
    exact (sixQuaternary_infiniteBase_singularPlanes M model inf).1
  have notSing : ¬(D:Set _)⊆singularCone (geometric E.F) := by
    intro h
    have low := affineDim_mono h
    rw [subspace_affineDim,rd,dimension] at low
    norm_num at low
  obtain ⟨x,hx,bad⟩ := Set.not_subset.mp notSing
  have zero : eval x (geometric E.F)=0 := by
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    rw [cubicMixedAddition (endpoint_geometricHomogeneous E),(su hu).1,(sv hv).1,
      eval_polar_eq_dot_gradient,eval_polar_eq_dot_gradient,
      show gradientAt (geometric E.F) u=0 from funext (su hu).2,
      show gradientAt (geometric E.F) v=0 from funext (sv hv).2]
    simp [dot]
  obtain ⟨j,nonzero⟩ : ∃j,eval x (pderiv j (geometric E.F))≠0 := by by_contra! all;exact bad ⟨zero,all⟩
  let Q := pderiv j (geometric E.F)
  let A := {W : Submodule K (Vec K 10) | finrank K W=6 ∧ W≤D ∧ ∀ y∈W,eval y Q=0}
  obtain ⟨finite,card⟩ := quadricSection_sixPlanes Q (endpoint_geometricHomogeneous E).pderiv D rd ⟨x,hx,nonzero⟩
  have uA : U∈A := ⟨ru,le_sup_left,fun y hy ↦ (su hy).2 j⟩
  have vA : V∈A := ⟨rv,le_sup_right,fun y hy ↦ (sv hy).2 j⟩
  have contains : ({U,V}:Set _)⊆A := Set.insert_subset uA (Set.singleton_subset_iff.mpr vA)
  have pair : ({U,V}:Set _)=A := Set.eq_of_subset_of_ncard_le contains ((Set.ncard_pair different) ▸ card) finite
  apply Set.Subset.antisymm
  · rintro W ⟨rw,sw⟩
    exact pair ▸ (show W∈A from ⟨rw,contained W rw sw,fun y hy ↦ (sw hy).2 j⟩)
  · exact Set.insert_subset ⟨ru,su⟩ (Set.singleton_subset_iff.mpr ⟨rv,sv⟩)

end DimensionGrowth
