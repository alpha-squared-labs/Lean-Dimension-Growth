/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineSingularPlanes
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernarySectionHessian
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryEndpointModels

/-! Each conjugate of the deletion plane of `Claim.singleLineSmallFibers` is recovered from the
first polars of the corresponding free space. Its orbit is thus no
larger than the bounded orbit of maximal singular components. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] {n f : ℕ}

private theorem freePolar_zero_iff {K : Type} [Field K] [Infinite K] {F : Poly K n}
    (M : NormalForms K 4 f) (L : Vec K n →ₗ[K] Vec K f × Vec K 4) (sur : Function.Surjective L)
    (val : ∀ x,eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual) (x : Vec K n) :
    M.mapValue (L x).2=0 ↔ ∀ h,(L h).2=0 → eval x (polar F h)=0 := by
  have polarValue (h) (free : (L h).2=0) : eval x (polar F h)=dot (L h).1 (M.mapValue (L x).2) := by
    rw [normalModel_freePolar M L val h free,eval_linearPullback]
    simp [dot,NormalForms.mapValue,smul_eq_C_mul]
  constructor
  · intro van h free
    rw [polarValue h free,van]
    exact dotProduct_zero _
  · intro vanish
    funext i
    obtain ⟨h,hh⟩ := sur (Pi.single i 1,0)
    have eq := (polarValue h (by rw [hh])).symm.trans (vanish h (by rw [hh]))
    simpa [hh,dot,Pi.single_apply] using eq

/-- The finite Galois orbit of the actual base-line preimage consists
of codimension-two planes containing the original free space. Its
cardinality counts distinct planes over the algebraic closure. -/
theorem singleLine_polarMaskOrbit [NeZero (2:Alg k)] (F : Poly k n) (hom : F.IsHomogeneous 3)
    (M : NormalForms (Alg k) 4 f) (hf : 1≤f) (L : Vec (Alg k) n →ₗ[Alg k] Vec (Alg k) f × Vec (Alg k) 4)
    (sur : Function.Surjective L) (values : ∀ x,eval x (geometric F)=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual)
    (line : singleLine M.base) (gen : M.genericallyFinite) (small : ∀ y≠0,affineDim (M.fiber y)≤1) :
    let S := ((LinearMap.snd (Alg k) (Vec (Alg k) f) (Vec (Alg k) 4)).comp L).ker
    ∃ P : Submodule (Alg k) (Vec (Alg k) n),
      (∀ x,x∈P ↔ M.mapValue (L x).2=0) ∧
      ∃ planes : Finset (Submodule (Alg k) (Vec (Alg k) n)),planes.card≤3*2^n ∧
        (∀ W,W∈planes ↔ ∃ σ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction n σ P=W) ∧
        ∀ W∈planes,finrank (Alg k) W+2=n ∧ S≤W ∧ (singularCone (geometric F)⊆(W:Set _)) := by
  classical
  intro S
  let K := Alg k
  let N := (LinearMap.snd K (Vec K f) (Vec K 4)).comp L
  have onto : Function.Surjective N := fun x ↦ by
    obtain ⟨v,hv⟩ := sur (0,x);exact ⟨v,congrArg Prod.snd hv⟩
  obtain ⟨U,rank,base⟩ := normalForms_singleLine_zeroFiber M line
  let P := U.comap N
  have mem (x) : x∈P ↔ M.mapValue (L x).2=0 := (Set.ext_iff.mp base _).symm
  obtain ⟨dimS,component,finite,cap⟩ := M.singleLine_freeSpace_components (hom.map _) hf L sur values line gen small
  have dimP : finrank K P+2=n := by
    have r := quotientComap_finrank N onto U
    have rk := N.finrank_range_add_finrank_ker
    rw [rank] at r
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at rk
    change finrank K S=n-4 at dimS
    change 2+finrank K S=finrank K P at r
    omega
  let Aut := K ≃ₐ[k] K
  let A (σ : Aut) := geometricPlaneAction n σ S
  let B (σ : Aut) := geometricPlaneAction n σ P
  have conj (σ : Aut) (x : Vec K n) : x∈B σ ↔ ∀ h∈A σ,eval x (polar (geometric F) h)=0 := by
    let c := extendVec (n:=n) σ.toRingHom
    have ontoC : Function.Surjective c := fun x ↦ ⟨extendVec σ.symm.toRingHom x,funext fun i ↦ σ.apply_symm_apply _⟩
    obtain ⟨v,rfl⟩ := ontoC x
    have inj : Function.Injective c := fun x y eq ↦ funext fun i ↦ σ.injective (congrFun eq i)
    constructor
    · rintro ⟨u,hu,eq⟩ h ⟨w,hw,rfl⟩
      have uv : u=v := inj eq
      have zero := (freePolar_zero_iff M L sur values v).mp ((mem v).mp (uv ▸ hu)) w hw
      exact (conjugatePolar_eval σ F w v).trans ((congrArg σ zero).trans σ.map_zero)
    · intro all
      refine ⟨v,(mem v).mpr ((freePolar_zero_iff M L sur values v).mpr ?_),rfl⟩
      intro w hw
      apply σ.injective
      exact (conjugatePolar_eval σ F w v).symm.trans ((all (c w) ⟨w,hw,rfl⟩).trans σ.map_zero.symm)
  let T := Set.range A
  have maps : Set.MapsTo (fun V : Submodule K (Vec K n) ↦ (V:Set _)) T {C | maxSingularComponent (geometric F) C} := by
    rintro _ ⟨σ,rfl⟩
    exact maxSingularComponent_conjugate σ F component
  have tf : T.Finite := finite.of_injOn maps SetLike.coe_injective.injOn
  have tc := (Set.ncard_le_ncard_of_injOn _ maps SetLike.coe_injective.injOn finite).trans cap
  choose pick pick_eq using fun V : T ↦ V.property
  let planes := tf.toFinset.attach.image fun V ↦ B (pick ⟨V.val,tf.mem_toFinset.mp V.property⟩)
  have orbit (W) : W∈planes ↔ ∃ σ,B σ=W := by
    constructor
    · intro h
      obtain ⟨v,_,eq⟩ := Finset.mem_image.mp h
      exact ⟨_,eq⟩
    · rintro ⟨σ,rfl⟩
      let V : T := ⟨A σ,⟨σ,rfl⟩⟩
      let v : tf.toFinset := ⟨V,tf.mem_toFinset.mpr V.property⟩
      refine Finset.mem_image.mpr ⟨v,Finset.mem_attach _ _,?_⟩
      change B (pick V)=B σ
      ext z
      rw [conj,conj,show A (pick V)=A σ from pick_eq V]
  have limit : planes.card≤3*2^n := by
    apply Finset.card_image_le.trans
    simpa only [Finset.card_attach,←Set.ncard_eq_toFinset_card T tf] using tc
  refine ⟨P,mem,planes,limit,orbit,?_⟩
  intro W hw
  obtain ⟨σ,rfl⟩ := (orbit W).mp hw
  have contains : singularCone (geometric F)⊆(B σ : Set _) := by
    intro z hz
    apply (conj σ z).mpr
    intro h _
    rw [eval_polar_eq_dot_gradient,show gradientAt (geometric F) z=0 from funext hz.2]
    exact dotProduct_zero _
  exact ⟨(congrArg (·+2) (geometricPlaneAction_finrank σ P)).trans dimP,component.2.2.1.trans contains,contains⟩

end DimensionGrowth
