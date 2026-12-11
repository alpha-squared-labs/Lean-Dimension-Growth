/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneQuadricQuotient
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLinePolarMaskOrbit
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLinePolarMaskOrbit
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.CubicSingularComponentBound
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernarySectionHessian
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSingular
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Intrinsic recovery and bounded Galois orbit of the omitted hyperplane.
The common zeros of the free polars are the preimage of x=y=0. Translation
by such a common zero preserves every free polar at t precisely when x(t)=0:
the xz term tests this at a lift with z=1. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineRankOneQuadric
variable {k : Type} [Field k] {n : ℕ}

private def baseTest (F : Poly k n) (S : Submodule k (Vec k n)) (b : Vec k n) : Prop :=
  ∀ a∈S,eval b (polar F a)=0

private def maskTest (F : Poly k n) (S : Submodule k (Vec k n)) (u : Vec k n) : Prop :=
  ∀ a∈S,∀ b,baseTest F S b → eval (u+b) (polar F a)=eval u (polar F a)

private theorem maskTest_iff [Infinite k] (F : Poly k n) (G : Poly k 4) (hg : G.IsHomogeneous 3)
    (L : Vec k n →ₗ[k] Vec k 4 × Vec k 4) (sur : Function.Surjective L)
    (form : ∀ x,eval x F=dot (L x).1 ((normal G hg).mapValue (L x).2)+eval (L x).2 G)
    (u : Vec k n) :
    let N := (LinearMap.snd k (Vec k 4) (Vec k 4)).comp L
    maskTest F N.ker u ↔ (L u).2 1=0 := by
  intro N
  have base (b) : baseTest F N.ker b ↔ (L b).2 0=0 ∧ (L b).2 1=0 := by
    change (∀ a,(L a).2=0 → eval b (polar F a)=0) ↔ _
    rw [←freePolar_zero_iff (normal G hg) L sur form,normal_value]
    constructor
    · intro h
      have x : (L b).2 0^2=0 := congrFun h 0
      have y : (L b).2 1^2=0 := congrFun h 1
      exact ⟨(pow_eq_zero_iff (by decide : 2≠0)).mp x,(pow_eq_zero_iff (by decide : 2≠0)).mp y⟩
    · rintro ⟨h,j⟩
      funext i;fin_cases i <;> simp [output,h,j]
  have read (w a : Vec k n) (ha : a∈N.ker) : eval w (polar F a)=dot (L a).1 (output (L w).2) := by
    rw [normalModel_freePolar (normal G hg) L form a ha,eval_linearPullback]
    simp [dot,smul_eq_C_mul,normal,forms,output,Fin.sum_univ_four]
  constructor
  · intro h
    obtain ⟨a,ha⟩ := sur (![0,0,0,1],0)
    obtain ⟨b,hb⟩ := sur (0,![0,0,1,0])
    have free : a∈N.ker := by change (L a).2=0;rw [ha]
    have good : baseTest F N.ker b := (base b).mpr (by simp [hb])
    have eq := h a free b good
    rw [read _ _ free,read _ _ free,ha,map_add,hb] at eq
    simpa [dot,output,Fin.sum_univ_four,mul_add] using eq
  · intro hu a ha b hb
    obtain ⟨b0,b1⟩ := (base b).mp hb
    rw [read _ _ ha,read _ _ ha,map_add]
    simp [dot,output,hu,b0,b1,Fin.sum_univ_four]

private theorem conjugateTests (F : Poly k n) (S : Submodule (Alg k) (Vec (Alg k) n))
    (σ : Alg k ≃ₐ[k] Alg k) (u : Vec (Alg k) n) :
    let c := extendVec (n:=n) σ.toRingHom
    let A := geometricPlaneAction n σ S
    (baseTest (geometric F) A (c u) ↔ baseTest (geometric F) S u) ∧
    (maskTest (geometric F) A (c u) ↔ maskTest (geometric F) S u) := by
  intro c A
  have cp (a x) : eval (c x) (polar (geometric F) (c a))=σ (eval x (polar (geometric F) a)) :=
    conjugatePolar_eval σ F a x
  have bas (v) : baseTest (geometric F) A (c v) ↔ baseTest (geometric F) S v := by
    constructor
    · intro h a ha
      have eq := h (c a) ⟨a,ha,rfl⟩
      rw [cp] at eq
      exact σ.injective (eq.trans σ.map_zero.symm)
    · rintro h _ ⟨a,ha,rfl⟩
      exact (cp a v).trans ((congrArg σ (h a ha)).trans σ.map_zero)
  refine ⟨bas u,?_⟩
  have add (b) : c u+c b=c (u+b) := funext fun i ↦ (σ.map_add _ _).symm
  have onto : Function.Surjective c := fun b ↦ ⟨extendVec σ.symm.toRingHom b,funext fun i ↦ σ.apply_symm_apply _⟩
  constructor
  · intro h a ha b hb
    have eq := h (c a) ⟨a,ha,rfl⟩ (c b) ((bas b).mpr hb)
    rw [add,cp,cp] at eq
    exact σ.injective eq
  · rintro h _ ⟨a,ha,rfl⟩ b hb
    obtain ⟨t,rfl⟩ := onto b
    change eval (c u+c t) (polar (geometric F) (c a))=eval (c u) (polar (geometric F) (c a))
    rw [add,cp,cp]
    exact congrArg σ (h a ha t ((bas t).mp hb))

/-- The marked hyperplane has at most 3·2ⁿ distinct conjugates. Every
conjugate contains the whole singular cone, hence the original coefficient space.
The statement applies to a geometric presentation in any original dimension. -/
theorem maskOrbit (F : Poly k n) (hom : F.IsHomogeneous 3) (cod : singularCodim F 3)
    (G : Poly (Alg k) 4) (hg : G.IsHomogeneous 3)
    (L : Vec (Alg k) n →ₗ[Alg k] Vec (Alg k) 4 × Vec (Alg k) 4) (sur : Function.Surjective L)
    (form : ∀ x,eval x (geometric F)=dot (L x).1 ((normal G hg).mapValue (L x).2)+eval (L x).2 G) :
    let K := Alg k
    let N := (LinearMap.snd K (Vec K 4) (Vec K 4)).comp L
    let P := ((LinearMap.proj (R:=K) (φ:=fun _ : Fin 4 ↦ K) 1).comp N).ker
    ∃ planes : Finset (Submodule K (Vec K n)),planes.card≤3*2^n ∧
      (∀ W,W∈planes ↔ ∃ σ : K ≃ₐ[k] K,geometricPlaneAction n σ P=W) ∧
      ∀ W∈planes,finrank K W+1=n ∧ N.ker≤W ∧ singularCone (geometric F)⊆(W:Set _) := by
  classical
  intro K N P
  let S := N.ker
  let M := normal G hg
  obtain ⟨d,dim,ar⟩ := cod
  have size : 4+4 ≤ n := by simpa [finrank_prod] using LinearMap.finrank_le_finrank_of_surjective sur
  have dimS := N.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (Prod.snd_surjective.comp sur),finrank_top,finrank_fin_fun,finrank_fin_fun] at dimS
  change 4+finrank K S=n at dimS
  have sing : (S:Set (Vec K n))⊆singularCone (geometric F) := fun v hv ↦ M.singular_of_normalZero L form v hv
  have rankS : finrank K S=d := by omega
  have positive : 0 < d := by omega
  have sizeS : finrank K S=(d-1)+1 := by omega
  have component : maxSingularComponent (geometric F) (S:Set _) :=
    ⟨⟨subspace_zeroLocus S,fun a x hx ↦ S.smul_mem a hx⟩,(subspaceIdeal_dimension S sizeS).1.2.1,
      sing,(subspace_affineDim S).trans ((congrArg (fun j : ℕ ↦ (j:WithBot ℕ∞)) (show finrank K S=d by omega)).trans dim.symm)⟩
  obtain ⟨finite,cap⟩ := cubic_maxSingularComponents_card (hom.map (algebraMap k K)) (by omega) dim (by omega)
  have rankP : finrank K P+1=n := by
    have eq : (LinearMap.proj (R:=K) (φ:=fun _ : Fin 4 ↦ K) 1).comp N≠0 := by
      obtain ⟨v,h⟩ := sur (0,![0,1,0,0])
      intro z
      have := LinearMap.congr_fun z v
      simp [N,h] at this
    exact (Module.Dual.finrank_ker_add_one_of_ne_zero eq).trans (finrank_fin_fun K)
  let Aut := K ≃ₐ[k] K
  let A (σ : Aut) := geometricPlaneAction n σ S
  let B (σ : Aut) := geometricPlaneAction n σ P
  have test := maskTest_iff (geometric F) G hg L sur form
  have conj (σ : Aut) (x : Vec K n) : x∈B σ ↔ maskTest (geometric F) (A σ) x := by
    let c := extendVec (n:=n) σ.toRingHom
    have onto : Function.Surjective c := fun b ↦ ⟨extendVec σ.symm.toRingHom b,funext fun i ↦ σ.apply_symm_apply _⟩
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact (conjugateTests F S σ v).2.mpr ((test v).mpr hv)
    · intro h
      obtain ⟨v,rfl⟩ := onto x
      exact ⟨v,(test v).mp ((conjugateTests F S σ v).2.mp h),rfl⟩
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
  refine ⟨planes,limit,orbit,?_⟩
  intro W hw
  obtain ⟨σ,rfl⟩ := (orbit W).mp hw
  have contains : singularCone (geometric F)⊆(B σ : Set _) := by
    intro z hz
    let c := extendVec (n:=n) σ.toRingHom
    let v := extendVec σ.symm.toRingHom z
    have cv : c v=z := funext fun i ↦ σ.apply_symm_apply _
    have bas : baseTest (geometric F) (A σ) (c v) := by
      intro a _
      rw [cv,eval_polar_eq_dot_gradient,show gradientAt (geometric F) z=0 from funext hz.2]
      exact dotProduct_zero _
    have h := (freePolar_zero_iff M L sur form v).mpr ((conjugateTests F S σ v).1.mp bas)
    rw [normal_value] at h
    have sq : (L v).2 1^2=0 := congrFun h 1
    exact ⟨v,(pow_eq_zero_iff (by decide : 2≠0)).mp sq,cv⟩
  exact ⟨(congrArg (·+1) (geometricPlaneAction_finrank σ P)).trans rankP,sing.trans contains,contains⟩

end DimensionGrowth.SingleLineRankOneQuadric
