/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.ResidualSystems.SingleLineResidualCriticalDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.ConjugatePlanePair
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagQuotient

/-! For a nonzero residual on the base line, a moving free plane has
exactly two conjugates. The intersection and sum descend over the field
of the original cubic, for every number of independent outputs. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n f t : ℕ}

/-- The slice of a conjugate free plane at a rank-one normal point fills
all solutions of the transpose Jacobian equation at that point. -/
private theorem projectedSlice_complete (E : Endpoint k n f t)
    (li : LinearIndependent (Alg k) E.H) (two : (2 : Alg k) ≠ 0)
    (σ : Alg k ≃ₐ[k] Alg k) (v : Vec (Alg k) n)
    (hv : v ∈ geometricPlaneAction n σ (geometricEndpointFreePlane E))
    (rank : (jacobian E.H (E.frame v).2).rank = 1)
    (one : finrank (Alg k) ((geometricPlaneAction n σ (geometricEndpointFreePlane E)).map
      (endpointNormalProjection E)) = 1) :
    ∀ y : Vec (Alg k) n, (E.frame y).2 = (E.frame v).2 →
      (jacobian E.H (E.frame v).2)ᵀ *ᵥ (E.frame y).1 + gradientAt E.G (E.frame v).2 = 0 →
      y ∈ geometricPlaneAction n σ (geometricEndpointFreePlane E) := by
  let K := Alg k
  let V := geometricPlaneAction n σ (geometricEndpointFreePlane E)
  let I := V.comap (endpointFreeLift E)
  let A := (jacobian E.H (E.frame v).2)ᵀ
  let G := gradientAt E.G (E.frame v).2
  have atV : A *ᵥ (E.frame v).1 + G = 0 := (endpointConjugate_singularProjection E li two σ v hv).2.2
  have into : I ≤ A.mulVecLin.ker := by
    intro b hb
    let u := endpointFreeLift E b
    have coord : E.frame u = (b,0) := E.frame.apply_symm_apply _
    have both := (endpointConjugate_singularProjection E li two σ (v+u) (V.add_mem hv hb)).2.2
    rw [map_add,coord] at both
    change (jacobian E.H ((E.frame v).2+0))ᵀ *ᵥ ((E.frame v).1+b) + gradientAt E.G ((E.frame v).2+0) = 0 at both
    simp only [add_zero] at both
    change A *ᵥ ((E.frame v).1+b)+G=0 at both
    rw [mulVec_add,add_right_comm,atV,zero_add] at both
    exact both
  have dimI := endpointFreeIntersectionRank E V
  rw [one,show finrank K V = f from (geometricPlaneAction_finrank σ _).trans (endpointFramePlane_finrank E.frame)] at dimI
  change finrank K I+1=f at dimI
  have dimK := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,Matrix.rank_transpose,rank,finrank_fin_fun] at dimK
  change 1+finrank K A.mulVecLin.ker=f at dimK
  have eq := Submodule.eq_of_le_of_finrank_eq into (show finrank K I = finrank K A.mulVecLin.ker by omega)
  intro y coord hy
  let b := (E.frame y).1-(E.frame v).1
  have inKer : b ∈ A.mulVecLin.ker := by
    change A *ᵥ ((E.frame y).1-(E.frame v).1) = 0
    rw [mulVec_sub,sub_eq_zero]
    exact add_right_cancel (hy.trans atV.symm)
  have free : endpointFreeLift E b ∈ V := (show b ∈ I from eq ▸ inKer)
  have actual : endpointFreeLift E b+v = y := by
    apply E.frame.injective
    rw [map_add,show E.frame (endpointFreeLift E b) = (b,0) from E.frame.apply_symm_apply _]
    exact Prod.ext (sub_add_cancel ..) ((zero_add _).trans coord.symm)
  exact actual ▸ V.add_mem free hv

/-- All orbit members sharing a normal line through a rank-one
projection agree, except for the original free plane. -/
theorem endpoint_rankOne_conjugatePair (E : Endpoint k n f t)
    (li : LinearIndependent (Alg k) E.H) (two : (2 : Alg k) ≠ 0)
    (σ : Alg k ≃ₐ[k] Alg k) (v : Vec (Alg k) n)
    (hv : v ∈ geometricPlaneAction n σ (geometricEndpointFreePlane E))
    (np : (E.frame v).2 ≠ 0) (rank : (jacobian E.H (E.frame v).2).rank = 1)
    (low : finrank (Alg k) ((endpointGaloisHull E).map (endpointNormalProjection E)) ≤ 1) :
    let U := geometricEndpointFreePlane E
    ∀ τ : Alg k ≃ₐ[k] Alg k, geometricPlaneAction n τ U = U ∨ geometricPlaneAction n τ U = geometricPlaneAction n σ U := by
  intro U
  let K := Alg k
  let P (τ : K ≃ₐ[k] K) := geometricPlaneAction n τ U
  let V := P σ
  let g := (E.frame v).2
  let N := endpointNormalProjection E
  let Z := (endpointGaloisHull E).map N
  have sub (τ) : (P τ).map N ≤ Z := Submodule.map_mono (le_iSup P τ)
  have gin : g ∈ V.map N := ⟨v,hv,rfl⟩
  have same : K ∙ g = Z := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem ..).mpr (sub σ gin)) (by rwa [finrank_span_singleton np])
  have one : finrank K (V.map N) = 1 := le_antisymm ((Submodule.finrank_mono (sub σ)).trans low)
    ((finrank_span_singleton np).symm.le.trans (Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem ..).mpr gin)))
  have overG (τ) (y : Vec K n) (hy : y ∈ P τ) (project : N y = g) : y ∈ V := by
    apply projectedSlice_complete E li two σ v hv rank one y project
    have coeff := (endpointConjugate_singularProjection E li two τ y hy).2.2
    change (jacobian E.H (N y))ᵀ *ᵥ (E.frame y).1 + gradientAt E.G (N y) = 0 at coeff
    rwa [project] at coeff
  intro τ
  by_cases flat : P τ ≤ U
  · exact Or.inl (Submodule.eq_of_le_of_finrank_eq flat (geometricPlaneAction_finrank τ U))
  right
  apply Submodule.eq_of_le_of_finrank_eq _ ((geometricPlaneAction_finrank τ U).trans (geometricPlaneAction_finrank σ U).symm)
  have proj (y) (hy : y ∈ P τ) : N y ∈ K ∙ g := same ▸ sub τ ⟨y,hy,rfl⟩
  have active (y) (hy : y ∈ P τ) (ny : N y ≠ 0) : y ∈ V := by
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (proj y hy)
    have na : a ≠ 0 := fun h ↦ ny (by rw [←ha,h,zero_smul])
    have proj' : N (a⁻¹ • y) = g := by rw [map_smul,←ha,inv_smul_smul₀ na]
    simpa only [smul_inv_smul₀ na] using V.smul_mem a (overG τ _ ((P τ).smul_mem a⁻¹ hy) proj')
  obtain ⟨z,hz,nz⟩ := not_le_iff_exists_mem_notMem.mp flat
  have nz' : N z ≠ 0 := nz
  intro y hy
  by_cases ny : N y = 0
  · have plus : N (y+z) ≠ 0 := by rwa [map_add,ny,zero_add]
    simpa only [add_sub_cancel_right] using V.sub_mem (active _ ((P τ).add_mem hy hz) plus) (active z hz nz')
  exact active y hy ny

/-- Over any perfect ground field of characteristic different from two,
a moving free plane for a nonzero base residual has a conjugate pair
with a ground-field intersection of dimension f-1 and span of dimension f+1. -/
theorem singleLine_nonzeroResidual_conjugateFlag [IsGalois k (Alg k)] [NeZero (2 : Alg k)]
    (E : Endpoint k n f 4) (li : LinearIndependent (Alg k) E.H)
    (line : singleLine (endpointNormalForms E li).base) (gen : (endpointNormalForms E li).genericallyFinite)
    (small : ∀ y ≠ 0, affineDim ((endpointNormalForms E li).fiber y) ≤ 1)
    (nonzero : ∃ p, (endpointNormalForms E li).mapValue p = 0 ∧ eval p E.G ≠ 0)
    (σ : Alg k ≃ₐ[k] Alg k)
    (moving : geometricPlaneAction n σ (geometricEndpointFreePlane E) ≠ geometricEndpointFreePlane E) :
    let U := geometricEndpointFreePlane E
    let V := geometricPlaneAction n σ U
    (∀ τ : Alg k ≃ₐ[k] Alg k, geometricPlaneAction n τ U = U ∨ geometricPlaneAction n τ U = V) ∧
      ∃ I D : Submodule k (Vec k n), baseSpace I = U ⊓ V ∧ baseSpace D = U ⊔ V ∧
        finrank k I + 1 = f ∧ finrank k D = f+1 := by
  intro U V
  let K := Alg k
  let N := endpointNormalProjection E
  let Z := (endpointGaloisHull E).map N
  obtain ⟨v,hv,np,_,rk,_,_⟩ := singleLine_moving_rankOne_singularProjection E li (NeZero.ne _) line gen small σ moving
  have low := singleLine_nonzeroResidual_hullProjection E li line nonzero
  have orbit := endpoint_rankOne_conjugatePair E li (NeZero.ne _) σ v hv np rk low
  have images (τ : K ≃ₐ[k] K) : extendVec (n:=n) τ.toRingHom '' (U:Set _) = (U:Set _) ∨
      extendVec (n:=n) τ.toRingHom '' (U:Set _) = (V:Set _) :=
    (orbit τ).imp (congrArg SetLike.coe) (congrArg SetLike.coe)
  obtain ⟨hi,hd⟩ := conjugatePlanes_descend U V moving.symm images ⟨σ,rfl⟩
  refine ⟨orbit,_,_,hi,hd,?_⟩
  rw [←baseSpace_finrank (planeFieldPoints k (U ⊓ V)),←baseSpace_finrank (planeFieldPoints k (U ⊔ V)),hi,hd]
  have dimU : finrank K U = f := endpointFramePlane_finrank E.frame
  have dimV : finrank K V = f := (geometricPlaneAction_finrank σ U).trans dimU
  have hull : U ⊔ V ≤ endpointGaloisHull E :=
    sup_le (endpointGaloisHull_contains E) (le_iSup (fun τ ↦ geometricPlaneAction n τ U) σ)
  have incl : U ⊔ V ≤ Z.comap N := hull.trans (Submodule.le_comap_map ..)
  have surN : Function.Surjective N := fun t ↦ ⟨E.frame.symm (0,t),congrArg Prod.snd (E.frame.apply_symm_apply _)⟩
  have total := quotientComap_finrank N surN Z
  change finrank K Z + finrank K N.ker = finrank K (Z.comap N) at total
  have dimN : finrank K N.ker = f := dimU
  have different : V ≠ U := moving
  have strict : U < U ⊔ V := lt_of_le_of_ne le_sup_left (fun eq ↦ different <|
    Submodule.eq_of_le_of_finrank_eq (eq ▸ (show V ≤ U ⊔ V from le_sup_right)) (dimV.trans dimU.symm))
  have jump := Submodule.finrank_lt_finrank_of_lt strict
  have cap := Submodule.finrank_mono incl
  have combine := Submodule.finrank_sup_add_finrank_inf_eq U V
  change finrank K Z ≤ 1 at low
  change finrank K U < finrank K ↥(U ⊔ V) at jump
  change finrank K ↥(U ⊔ V) ≤ finrank K (Z.comap N) at cap
  change finrank K ↥(U ⊔ V) + finrank K ↥(U ⊓ V) = finrank K U + finrank K V at combine
  change finrank K ↥(U ⊓ V) + 1 = f ∧ finrank K ↥(U ⊔ V) = f+1
  constructor <;> omega

end DimensionGrowth
