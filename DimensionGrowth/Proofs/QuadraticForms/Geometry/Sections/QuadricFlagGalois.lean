/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHyperplane
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexHeight
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.KrullDimension.Basic

/-! Descent of the hyperplane in the quadric-span count in effective rank at least ten. The span
of the quadric may move under Galois. Its normal hyperplane is nevertheless fixed if it contains
all maximal singular components. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth
variable {K : Type} [Field K] {n : ℕ}

private theorem autVanishingIdeal (σ : Alg K ≃ₐ[K] Alg K) (Z : Set (Vec (Alg K) n)) :
    vanishingIdeal (Alg K) (extendVec σ.toRingHom '' Z) =
      (vanishingIdeal (Alg K) Z).map (MvPolynomial.mapEquiv (Fin n) σ.toRingEquiv).toRingHom := by
  let e := MvPolynomial.mapEquiv (Fin n) σ.toRingEquiv
  have mem (g : Poly (Alg K) n) : e g ∈ vanishingIdeal _ (extendVec σ.toRingHom '' Z) ↔
      g ∈ vanishingIdeal (Alg K) Z := by
    constructor
    · intro h x hx
      apply σ.injective
      exact (MvPolynomial.map_eval σ.toRingHom x g).trans ((h _ ⟨x,hx,rfl⟩).trans σ.map_zero.symm)
    · rintro h _ ⟨x,hx,rfl⟩
      exact (MvPolynomial.map_eval σ.toRingHom x g).symm.trans ((congrArg σ (h x hx)).trans σ.map_zero)
  ext g
  obtain ⟨p,rfl⟩ := e.surjective g
  rw [mem,Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
  exact ⟨fun h ↦ ⟨p,h,rfl⟩,fun ⟨z,hz,eq⟩ ↦ (e.injective eq) ▸ hz⟩

theorem geometricAut_affineDim (σ : Alg K ≃ₐ[K] Alg K) (Z : Set (Vec (Alg K) n)) :
    affineDim (extendVec σ.toRingHom '' Z) = affineDim Z := by
  let e := MvPolynomial.mapEquiv (Fin n) σ.toRingEquiv
  let V := extendVec σ.toRingHom '' Z
  let I := vanishingIdeal (Alg K) Z
  let J := vanishingIdeal (Alg K) V
  have he : J = I.map e.toRingHom := autVanishingIdeal σ Z
  exact (ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv I J e he)).symm

private theorem geometricAut_eval (σ : Alg K ≃ₐ[K] Alg K) (P : Poly K n) (x : Vec (Alg K) n) :
    eval (extendVec σ.toRingHom x) (geometric P) = σ (eval x (geometric P)) := by
  have fixed : MvPolynomial.map σ.toRingHom (geometric P) = geometric P := by
    rw [geometric,MvPolynomial.map_map]
    exact congrArg (fun φ : K →+* Alg K ↦ MvPolynomial.map φ P) (RingHom.ext σ.commutes)
  have eq := MvPolynomial.map_eval σ.toRingHom x (geometric P)
  rw [fixed] at eq
  exact eq.symm

/-- Conjugation preserves the original maximal component condition,
including its dimension relative to the same singular cone. -/
theorem maxSingularComponent_conjugate (σ : Alg K ≃ₐ[K] Alg K) (F : Poly K n)
    {Z : Set (Vec (Alg K) n)} (component : maxSingularComponent (geometric F) Z) :
    maxSingularComponent (geometric F) (extendVec σ.toRingHom '' Z) := by
  let φ := extendVec (n := n) σ.toRingHom
  let e := MvPolynomial.mapEquiv (Fin n) σ.toRingEquiv
  have bij : Function.Bijective φ := ⟨fun a b eq ↦ funext fun i ↦ σ.injective (congrFun eq i),
    fun x ↦ ⟨extendVec σ.symm.toRingHom x,funext fun i ↦ σ.apply_symm_apply (x i)⟩⟩
  have closed : algebraicSet (φ '' Z) := by
    refine Set.Subset.antisymm ?_ (zeroLocus_vanishingIdeal_le _)
    rintro x hx
    obtain ⟨v,rfl⟩ := bij.2 x
    refine ⟨v,component.1.1.le (fun g hg ↦ σ.injective ?_),rfl⟩
    have mem : e g ∈ vanishingIdeal (Alg K) (φ '' Z) := by
      rw [autVanishingIdeal]; exact Ideal.mem_map_of_mem _ hg
    exact (MvPolynomial.map_eval σ.toRingHom v g).trans ((hx _ mem).trans σ.map_zero.symm)
  have prime : (vanishingIdeal (Alg K) (φ '' Z)).IsPrime := by
    rw [autVanishingIdeal]
    let := component.2.1
    exact Ideal.map_isPrime_of_surjective e.surjective (by simp)
  refine ⟨⟨closed,?_⟩,prime,?_,(geometricAut_affineDim σ Z).trans component.2.2.2⟩
  · rintro a _ ⟨x,hx,rfl⟩
    exact ⟨σ.symm a • x,component.1.2 _ x hx,funext fun i ↦ by simp [extendVec]⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨van,der⟩ := component.2.2.1 hx
    refine ⟨(geometricAut_eval σ F x).trans ((congrArg σ van).trans σ.map_zero),fun i ↦ ?_⟩
    have eq : pderiv i (geometric F) = geometric (pderiv i F) := pderiv_map ..
    rw [eq,geometricAut_eval,← eq,der,map_zero]

theorem geometricPlaneAction_finrank (σ : Alg K ≃ₐ[K] Alg K) (U : Submodule (Alg K) (Vec (Alg K) n)) :
    finrank (Alg K) (geometricPlaneAction n σ U) = finrank (Alg K) U := by
  have d := geometricAut_affineDim σ (U : Set (Vec (Alg K) n))
  rw [← show (geometricPlaneAction n σ U : Set (Vec (Alg K) n)) = extendVec σ.toRingHom '' (U : Set _) from rfl] at d
  rw [subspace_affineDim,subspace_affineDim] at d
  exact_mod_cast d

theorem geometricPlaneAction_span (σ : Alg K ≃ₐ[K] Alg K) (Z : Set (Vec (Alg K) n)) :
    geometricPlaneAction n σ (Submodule.span (Alg K) Z) = Submodule.span (Alg K) (extendVec σ.toRingHom '' Z) := by
  let : RingHomSurjective σ.toRingEquiv.toRingHom := ⟨σ.surjective⟩
  let f : Vec (Alg K) n →ₛₗ[σ.toRingEquiv.toRingHom] Vec (Alg K) n := {
    toFun := extendVec σ.toRingHom
    map_add' := fun x y ↦ funext fun i ↦ σ.map_add (x i) (y i)
    map_smul' := fun a x ↦ funext fun i ↦ σ.map_mul a (x i) }
  exact Submodule.map_span f Z

/-- Transport of a transverse flag in original coordinates, including
the rank of its restricted quadratic form under semilinear conjugation. -/
theorem normalFlag_conjugate (σ : Alg K ≃ₐ[K] Alg K) (F : Poly K n)
    {A S H : Submodule (Alg K) (Vec (Alg K) n)} {R : ℕ} (flag : normalFlag (geometric F) A S H R) :
    normalFlag (geometric F) (geometricPlaneAction n σ A) (geometricPlaneAction n σ S)
      (geometricPlaneAction n σ H) R := by
  let c := extendVec (n := n) σ.toRingHom
  let a := geometricPlaneAction (K := K) n σ
  have maps (U : Submodule (Alg K) (Vec (Alg K) n)) (x : Vec (Alg K) n) : c x ∈ a U ↔ x ∈ U :=
    ⟨fun ⟨z,hz,h⟩ ↦ (show z=x from funext fun j ↦ σ.injective (congrFun h j)) ▸ hz,fun h ↦ ⟨_,h,rfl⟩⟩
  have onto : Function.Surjective c := fun x ↦ ⟨extendVec σ.symm.toRingHom x,funext fun i ↦ σ.apply_symm_apply _⟩
  obtain ⟨as,sh,hd,y,Q,ny,sym,hy,grad,rad,rank⟩ := flag
  let M := Q.map σ.toRingHom
  have pairing (x z : Vec (Alg K) n) : σ (dot z (Q *ᵥ x)) = dot (c z) (M *ᵥ c x) := by
    change σ.toRingHom (z ⬝ᵥ Q *ᵥ x) = _
    rw [σ.toRingHom.map_dotProduct,show σ.toRingHom ∘ (Q *ᵥ x) = M *ᵥ c x from
      funext (σ.toRingHom.map_mulVec Q x)]
    rfl
  refine ⟨a.monotone as,a.monotone sh,(geometricPlaneAction_finrank σ H) ▸ hd,c y,M,?_,?_,?_,?_,?_,?_⟩
  · exact fun zero ↦ ny (funext fun i ↦ σ.injective ((congrFun zero i).trans σ.map_zero.symm))
  · ext i j; exact congrArg σ (sym.apply i j)
  · ext z
    obtain ⟨x,rfl⟩ := onto z
    exact (maps H x).trans ((Set.ext_iff.mp hy x).trans (by
      change dot y x = 0 ↔ dot (c y) (c x) = 0
      rw [← show σ (dot y x) = dot (c y) (c x) from σ.toRingHom.map_dotProduct y x]
      exact (map_eq_zero_iff σ σ.injective).symm))
  · rintro _ ⟨x,hx,rfl⟩ i
    have eq : pderiv i (geometric F) = geometric (pderiv i F) := pderiv_map ..
    change eval (c x) (pderiv i (geometric F)) = quad M (c x) * σ (y i)
    rw [eq,show eval (c x) (geometric (pderiv i F)) = _ from geometricAut_eval σ (pderiv i F) x,
      ← eq,grad _ hx,map_mul]
    exact congrArg (· * σ (y i)) (pairing x x)
  · ext z
    obtain ⟨x,rfl⟩ := onto z
    rw [SetLike.mem_coe,maps A x,← SetLike.mem_coe (p := A),rad]
    change (_ ∧ _) ↔ (_ ∧ _)
    refine and_congr (maps S x).symm ⟨?_,?_⟩
    · rintro h _ ⟨w,hw,rfl⟩
      exact (pairing x w).symm.trans ((congrArg σ (h w hw)).trans σ.map_zero)
    · intro h w hw
      exact σ.injective ((pairing x w).trans ((h _ ((maps S w).mpr hw)).trans σ.map_zero.symm))
  · rwa [geometricPlaneAction_finrank,geometricPlaneAction_finrank]

/-- The fixed-field argument for the hyperplane applies, in particular,
to original finite residue fields of odd characteristic. -/
theorem quadricFlag_groundPlane_of_containment [IsGalois K (Alg K)] [NeZero (2:Alg K)]
    (F : Poly K n) (hom : F.IsHomogeneous 3)
    {Z : Set (Vec (Alg K) n)} (comp : maxSingularComponent (geometric F) Z)
    {A H : Submodule (Alg K) (Vec (Alg K) n)} {R : ℕ}
    (flag : normalFlag (geometric F) A (Submodule.span (Alg K) Z) H R)
    (small : finrank (Alg K) H ≤ finrank (Alg K) (Submodule.span (Alg K) Z)+2) (rank : 3 ≤ R)
    (inside : ∀ W, maxSingularComponent (geometric F) W → W ⊆ (H : Set _)) :
    baseSpace (planeFieldPoints K H) = H := by
  apply baseSpace_of_galoisStable H
  intro σ
  have sub := Submodule.span_le.mpr (inside _ (maxSingularComponent_conjugate σ F comp))
  rw [← geometricPlaneAction_span σ Z] at sub
  exact congrArg SetLike.coe (quadricNormalFlags_sameHyperplane (hom.map _) flag
    (normalFlag_conjugate σ F flag) small rank sub)

/-- Descent of the whole section vertex and the translation law over
the original characteristic-zero field. -/
theorem quadricFlag_descends_of_containment [CharZero K] (F : Poly K n) (hom : F.IsHomogeneous 3)
    {Z : Set (Vec (Alg K) n)} (comp : maxSingularComponent (geometric F) Z)
    {A H : Submodule (Alg K) (Vec (Alg K) n)} {R : ℕ}
    (flag : normalFlag (geometric F) A (Submodule.span (Alg K) Z) H R)
    (small : finrank (Alg K) H ≤ finrank (Alg K) (Submodule.span (Alg K) Z)+2) (rank : 3 ≤ R)
    (inside : ∀ W, maxSingularComponent (geometric F) W → W ⊆ (H : Set _)) :
    ∃ H₀ E₀ : Submodule K (Vec K n), baseSpace H₀ = H ∧
      (baseSpace E₀ : Set _) = sectionVertex (geometric F) H ∧ invariantSection F H₀ E₀ := by
  have descend := quadricFlag_groundPlane_of_containment F hom comp flag small rank inside
  let H₀ := planeFieldPoints K H
  have hr := baseSpace_finrank H₀
  change baseSpace H₀ = H at descend
  rw [descend] at hr
  exact ⟨H₀,sectionVertexSpace F H₀,descend,descend ▸ congrArg SetLike.coe (sectionVertex_baseChange F hom H₀),
    sectionVertex_invariant F H₀ (hr ▸ flag.2.2.1)⟩

end DimensionGrowth
