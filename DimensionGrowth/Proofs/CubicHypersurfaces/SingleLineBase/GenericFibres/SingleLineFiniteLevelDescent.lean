/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineUnramifiedBaseDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineRationalFrames

/-! Finiteness of every nonzero output level forces full transverse
rank along the single base line and a rational free plane. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem singleLine_finiteLevels_baseRank {k : Type} [Field k] [IsAlgClosed k] {f : ℕ}
    (M : NormalForms k 4 f) (line : singleLine M.base) (two : (2:k)≠0)
    (finite : ∀ y≠0,(M.fiber y).Finite) (p : Vec k 4) (np : p≠0) (hp : M.mapValue p=0) :
    2≤(jacobian M.outputs p).rank := by
  let : NeZero (2:k) := ⟨two⟩
  obtain ⟨J,d,zset⟩ := normalForms_singleLine_zeroFiber M line
  have base (x) : M.mapValue x=0 ↔ x∈J := Set.ext_iff.mp zset _
  obtain ⟨D,marked⟩ := quaternaryBaseFrame_marked M J d fun x hx ↦ (base x).mpr hx
  have exactBase (x z) : M.mapValue (D.source (x,z))=0 ↔ x=0 := (base _).trans (marked x z)
  obtain ⟨⟨x,z⟩,rfl⟩ := D.source.surjective p
  obtain rfl := (exactBase x z).mp hp
  have nz : z≠0 := by rintro rfl;exact np D.source.map_zero
  have columns (x : Vec k 2) (nx : x≠0) : Function.Injective (D.columns x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v zero
    by_contra nonzero
    let shift (a : k) := D.source (x,a • v)
    have inj : Function.Injective shift := fun a b eq ↦ smul_left_injective k nonzero (congrArg Prod.snd (D.source.injective eq))
    have active : M.mapValue (D.source (x,0))≠0 := fun eq ↦ nx ((exactBase x 0).mp eq)
    apply (Set.infinite_range_of_injective inj)
    apply (finite _ active).subset
    rintro _ ⟨a,rfl⟩
    change M.mapValue (D.source (x,a • v))=M.mapValue (D.source (x,0))
    rw [D.split_columns,D.split_columns x 0,map_smul,zero,smul_zero,map_zero,add_zero]
  have transverse : Function.Injective (D.transverse z) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u zero
    by_contra nu
    apply nz
    apply columns u nu
    rw [map_zero,←D.transverse_apply z u,zero]
  have dim : finrank k (D.transverse z).range=2 :=
    (LinearEquiv.ofInjective _ transverse).finrank_eq.symm.trans (finrank_fin_fun ..)
  let A := (jacobian M.outputs (D.source (0,z))).mulVecLin
  have inside : (D.transverse z).range≤A.range := by
    rintro _ ⟨u,rfl⟩
    exact ⟨D.source (u,0),D.jacobian_base_apply (fun a ↦ (exactBase 0 a).mpr rfl) z u 0⟩
  calc
    2 = finrank k (D.transverse z).range := dim.symm
    _ ≤ finrank k A.range := Submodule.finrank_mono inside
    _ = _ := finrank_range_mulVecLin (jacobian M.outputs (D.source (0,z)))

/-- Rational output and source coordinates for every system whose
nonzero geometric output levels are finite. The new geometric model
retains this property over every nonzero output. -/
theorem singleLine_finiteLevels_rationalFrame {k : Type} [Field k] [IsGalois k (Alg k)] {f : ℕ}
    {F : Poly k (f+4)} (hom : F.IsHomogeneous 3) (two : (2:Alg k)≠0)
    (model : geomNormal F 4 f (fun M ↦ singleLine M.base ∧ ∀ y≠0,(M.fiber y).Finite)) :
    ∃ (e : Vec k (f+4) ≃ₗ[k] (Vec k f × Vec k 4)) (H : NormalForms k 4 f)
      (N : NormalForms (Alg k) 4 f),singleLine N.base ∧ (∀ y≠0,(N.fiber y).Finite) ∧
      (∀ i,N.outputs i=geometric (H.outputs i)) ∧ ∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual := by
  obtain ⟨M,⟨L,onto,values⟩,line,finite⟩ := model
  let K := Alg k
  have dims : finrank K (Vec K (f+4))=finrank K (Vec K f × Vec K 4) := by simp [finrank_prod]
  let J := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto,onto⟩
  let E : Endpoint k (f+4) f 4 := ⟨F,Set.univ,Set.univ,J,M.outputs,M.quadratic,M.residual,M.cubic,
    fun _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl,values⟩
  have stable := singleLine_unramified_freePlane_stable E M.independent line two (singleLine_finiteLevels_baseRank M line two finite)
  obtain ⟨e,H,N,S,D,read,defined,phase⟩ := stablePlane_rationalNormalFrame hom M J values
    (fun σ x hx ↦ show extendVec σ.toRingHom x∈geometricEndpointFreePlane E from
      stable σ ▸ (show extendVec σ.toRingHom x∈geometricPlaneAction (f+4) σ (geometricEndpointFreePlane E) from ⟨x,hx,rfl⟩))
  refine ⟨e,H,N,?_,?_,defined,phase⟩
  · obtain ⟨U,dim,fibre⟩ := normalForms_singleLine_zeroFiber M line
    let W := U.comap S.toLinearMap
    have rk := (Submodule.equivMapOfInjective S.toLinearMap S.injective W).finrank_eq
    rw [Submodule.map_comap_eq_of_surjective S.surjective] at rk
    refine ⟨W,rk.trans dim,Set.ext fun y ↦ ?_⟩
    change N.mapValue y.rep=0 ↔ S y.rep∈U
    rw [read,D.map_eq_zero_iff]
    exact Set.ext_iff.mp fibre _
  · intro y ny
    have pull : N.fiber y=S ⁻¹' M.fiber (D.symm y) := by
      ext x
      change N.mapValue x=y ↔ M.mapValue (S x)=D.symm y
      rw [read,D.eq_symm_apply]
    rw [pull]
    exact (finite _ (fun z ↦ ny (D.symm.map_eq_zero_iff.mp z))).preimage S.injective.injOn

end DimensionGrowth
