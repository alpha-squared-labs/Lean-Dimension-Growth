/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Convolution.FourierConvolutionKernel
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTripleCoordinates
import Mathlib.AlgebraicGeometry.AffineSpace

/-! The projection of the triple Fourier space to its two outer vectors is
the relative affine space of the middle vector, in polynomial coordinates. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Blowup Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000
variable (k : Type) [Field k] (m : ℕ)
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "π" => fourierVectorBase k m
local notation "p₁" => pullback.fst (π) (π)
local notation "p₂" => pullback.snd (π) (π)
local notation "q₁" => tripleProduct₁₂ (π) (π) (π)
local notation "q₂" => tripleProduct₂₃ (π) (π) (π)
local notation "Y" => tripleProduct (π) (π) (π)
local notation "B" => pullback (π) (π)
local notation "mid" => (q₁) ≫ (p₂)

theorem vectorOuterBase : ((q₁) ≫ (p₁)) ≫ (π) = ((q₂) ≫ (p₂)) ≫ (π) := by
  rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,Category.assoc,pullback.condition,Category.assoc]

/-- Forget the middle integration variable of the Fourier square. -/
@[expose] def vectorOuterProjection : (Y) ⟶ (B) := pullback.lift ((q₁) ≫ (p₁)) ((q₂) ≫ (p₂)) (vectorOuterBase k m)

local notation "out" => vectorOuterProjection k m

/-- Keeping the middle vector and the pair of outer vectors exhibits the
triple product as the relative vector space over that pair. -/
theorem vectorOuter_isPullback : IsPullback (mid) (out) (π) ((p₁) ≫ (π)) := by
  have outer₁ : (out) ≫ (p₁) = (q₁) ≫ (p₁) := pullback.lift_fst ..
  have outer₂ : (out) ≫ (p₂) = (q₂) ≫ (p₂) := pullback.lift_snd ..
  have center : (q₁) ≫ (p₂) = (q₂) ≫ (p₁) := pullback.condition
  refine ⟨⟨by rw [← Category.assoc (out),outer₁,Category.assoc,Category.assoc,pullback.condition]⟩,
    ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
  · intro c
    let left := pullback.lift (c.snd ≫ (p₁)) c.fst (by simpa only [Category.assoc] using c.condition.symm)
    let right := pullback.lift c.fst (c.snd ≫ (p₂)) (by
      rw [Category.assoc,← pullback.condition]; exact c.condition)
    exact pullback.lift left right (by simp [left,right])
  · intro c
    simp
  · intro c
    apply pullback.hom_ext <;> simp [vectorOuterProjection]
  · intro c f h₁ h₂
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simpa [Category.assoc,outer₁] using congrArg (· ≫ (p₁)) h₂
      · simpa [Category.assoc] using h₁
    · apply pullback.hom_ext
      · simpa [Category.assoc,←center] using h₁
      · simpa [Category.assoc,outer₂] using congrArg (· ≫ (p₂)) h₂

variable {A : Type} [CommRing A] [Algebra k A]
local notation "mapA" => Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin m) (algebraMap k A)))
local notation "prA" => Spec.map (CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial (Fin m) A))
local notation "str" => Spec.algebraMap k A

/-- Polynomial coordinates describe the base change of affine m-space over
any affine k-algebra, with the indicated polynomial map. -/
theorem vectorBaseChange_isPullback : IsPullback (mapA) (prA) (π) (str) := by
  let e := AffineSpace.SpecIso (Fin m) (.of A)
  let f := AffineSpace.SpecIso (Fin m) (.of k)
  refine (AffineSpace.isPullback_map (n := Fin m) (str)).of_iso e f (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [e,f,Spec.algebraMap,AffineSpace.map_SpecMap]
  · simp only [Iso.refl_hom,Category.comp_id]; exact (Iso.inv_comp_eq _).mp (AffineSpace.SpecIso_inv_over (n := Fin m) (.of A))
  · simp only [Iso.refl_hom,Category.comp_id]; change _ = f.hom ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C); rw [← AffineSpace.SpecIso_inv_over, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  · simp

/-- At any pair of outer vectors over a k-algebra the original polynomial
scheme in the middle variables is the Cartesian fibre of the projection. -/
theorem vectorOuter_affineFibre (b : Spec (.of A) ⟶ (B)) (baseEq : b ≫ (p₁) ≫ (π) = (str)) :
    ∃ a : Spec (.of (MvPolynomial (Fin m) A)) ⟶ (Y),
      a ≫ (mid) = (mapA) ∧ IsPullback a (prA) (out) b := by
  let sq := vectorOuter_isPullback k m
  let sq' := vectorBaseChange_isPullback (A := A) k m
  let a := sq.lift (mapA) ((prA) ≫ b) (by rw [Category.assoc,baseEq]; exact sq'.w)
  have first : a ≫ (mid) = (mapA) := sq.lift_fst ..
  have second : a ≫ (out) = (prA) ≫ b := sq.lift_snd ..
  refine ⟨a,first,IsPullback.of_right ?_ second sq⟩
  rw [first,baseEq]
  exact sq'

private theorem ringHom_sum {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (v : Fin m → R) :
    f (∑ i, v i) = ∑ i, f (v i) := map_sum f _ _

local notation "ev" v => Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k A) v))

/-- An outer vector over an affine k-algebra, with its structure map. -/
theorem vectorPoint_over (x : Fin m → A) : (ev x) ≫ (π) = (str) := by
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext fun a ↦ MvPolynomial.eval₂Hom_C _ _ _

/-- The pair of affine points selecting the two exterior Fourier variables. -/
@[expose] def vectorOuterPair (x z : Fin m → A) : Spec (.of A) ⟶ (B) :=
  pullback.lift (ev x) (ev z) ((vectorPoint_over k m x).trans (vectorPoint_over k m z).symm)

/-- The sum phase over the pair (x,z) is exactly the affine polynomial
with coefficients xᵢ+zᵢ on the entire middle affine space. -/
theorem vectorConvolution_affinePhase (x z : Fin m → A) :
    ∃ a : Spec (.of (MvPolynomial (Fin m) A)) ⟶ (Y),
      IsPullback a (prA) (out) (vectorOuterPair k m x z) ∧
      a ≫ vectorConvolutionPhase k m = Spec.map (CommRingCat.ofHom
        (Polynomial.aeval (R := k) (∑ i : Fin m, MvPolynomial.X i * MvPolynomial.C (x i + z i) : MvPolynomial (Fin m) A)).toRingHom) := by
  let b := vectorOuterPair k m x z
  have h₁ : b ≫ (p₁) = (ev x) := pullback.lift_fst ..
  have h₂ : b ≫ (p₂) = (ev z) := pullback.lift_snd ..
  obtain ⟨a,ha,sq⟩ := vectorOuter_affineFibre k m b (by rw [← Category.assoc,h₁,vectorPoint_over])
  refine ⟨a,sq,hom_ext_of_specHomRingHom (Polynomial.ringHom_ext (fun c ↦ ?_) ?_)⟩
  · have hx : a ≫ (q₁) ≫ (p₁) = (prA) ≫ (ev x) := by
      simpa only [Category.assoc,vectorOuterProjection,pullback.lift_fst,h₁] using congrArg (· ≫ (p₁)) sq.w
    have hBase : (a ≫ vectorConvolutionPhase k m) ≫ affineLineStructureMap k = (prA) ≫ (str) := calc
      _ = (a ≫ (q₁) ≫ (p₁)) ≫ (π) := by simp only [Category.assoc,vectorConvolutionPhase_over]
      _ = _ := by rw [hx,Category.assoc,vectorPoint_over]
    rw [specHomRingHom_C,hBase]
    change specHomRingHom ((prA) ≫ Spec.map (CommRingCat.ofHom (algebraMap k A))) c = _
    rw [specHomRingHom_comp_specMap]
    simp only [specHomRingHom_specMap]
    simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,Polynomial.aeval_C]
    rfl
  · change affineLineCoordinate k (a ≫ vectorConvolutionPhase k m) = _
    have hx : a ≫ (q₁) ≫ (p₁) = (prA) ≫ (ev x) := by
      simpa only [Category.assoc,vectorOuterProjection,pullback.lift_fst,h₁] using congrArg (· ≫ (p₁)) sq.w
    have hz : a ≫ (q₂) ≫ (p₂) = (prA) ≫ (ev z) := by
      simpa only [Category.assoc,vectorOuterProjection,pullback.lift_snd,h₂] using congrArg (· ≫ (p₂)) sq.w
    rw [vectorConvolutionPhase_coordinate,ha,hx,hz,specHomRingHom_specMap]
    simp only [specHomRingHom_comp_specMap,specHomRingHom_specMap,RingHom.comp_apply,MvPolynomial.map_X,
      MvPolynomial.eval₂Hom_X',AlgHom.toRingHom_eq_coe,RingHom.coe_coe,Polynomial.aeval_X,
      ringHom_sum,RingHom.map_mul,RingHom.map_add]

end DimensionGrowth.Fourier
