/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseInteriorDescent
import TauCeti.RingTheory.AdjoinRoot.Basic

/-! The Artin–Schreier phase cover itself is the pullback of the finite
reciprocal cover to the punctured reciprocal chart (Katz–Laumon 2.4.2). -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open scoped TensorProduct
namespace DimensionGrowth.Fourier
open ArtinSchreierTwist
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem rootSquare {R W : Type} [CommRing R] [CommRing W] [Algebra R W]
    (P : R[X]) (P' : W[X]) (h : P.map (algebraMap R W) = P') :
    IsPullback (Spec.map (CommRingCat.ofHom (AdjoinRoot.map (algebraMap R W) P P' (dvd_of_eq h.symm))))
      (Spec.algebraMap W (AdjoinRoot P')) (Spec.algebraMap R (AdjoinRoot P)) (Spec.algebraMap R W) := by
  subst P'
  let E := AdjoinRoot.algebraTensorAlgEquiv W P
  let f := AdjoinRoot.map (algebraMap R W) P (P.map (algebraMap R W)) (dvd_refl _)
  apply isPullback_SpecMap_of_isPushout
  apply (CommRingCat.isPushout_tensorProduct R W (AdjoinRoot P)).flip.of_iso (.refl _) (.refl _) (.refl _)
    E.toRingEquiv.toCommRingCatIso (by simp) (by simp)
  · apply CommRingCat.hom_ext
    apply AdjoinRoot.ringHom_ext
    · ext r
      change E (1 ⊗ₜ[R] (algebraMap R (AdjoinRoot P) r)) = f (AdjoinRoot.of P r)
      have w := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (CommRingCat.isPushout_tensorProduct R W (AdjoinRoot P)).w) r
      change algebraMap W (W ⊗[R] AdjoinRoot P) (algebraMap R W r) = (1:W) ⊗ₜ[R] (algebraMap R (AdjoinRoot P) r) at w
      rw [← w]
      exact (E.commutes _).trans (AdjoinRoot.map_of ..).symm
    · change E (1 ⊗ₜ[R] AdjoinRoot.root P) = f (AdjoinRoot.root P)
      exact (AdjoinRoot.algebraTensorAlgEquiv_one_tmul_root ..).trans (AdjoinRoot.map_root ..).symm
  · apply CommRingCat.hom_ext
    exact RingHom.ext E.commutes

variable {R W : Type} [CommRing R] [CommRing W] [Nontrivial W] [Algebra R W]
    (k : Type) [Field k] [Fintype k] [Algebra k W] (ξ : R) (y : Rˣ) (x : Wˣ) (hx : algebraMap R W ξ = (x:W))
local notation "q" => Fintype.card k
local notation "yW" => Units.map (algebraMap R W).toMonoidHom y
local notation "r" => ((x⁻¹ * (yW) : Wˣ):W)
local notation "C" => siteObject k (r) (finiteEtale_fibre k W (r)).1
local notation "P" => infinityFinitePolynomial (q) ξ y
local notation "P₁" => infinityFinitePolynomial (q) (x:W) (yW)
local notation "eqv" => infinityInteriorCoverIso k x (yW)
local notation "E" => Scheme.Spec.mapIso (eqv).toRingEquiv.toCommRingCatIso.op

include hx in
omit [Nontrivial W] [Field k] [Algebra k W] in
private theorem polynomial_baseChange : (P).map (algebraMap R W) = (P₁) := by
  simp only [infinityFinitePolynomial,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_mul,Polynomial.map_C,Polynomial.map_one,map_mul,hx,Units.coe_map_inv]
  rfl

local notation "hP" => polynomial_baseChange k ξ y x hx
local notation "f" => AdjoinRoot.map (algebraMap R W) (P) (P₁) (dvd_of_eq (hP).symm)

/-- Inclusion of the affine phase cover into the compactifying reciprocal cover. -/
def phaseReciprocalInclusion : (C).left ⟶ Spec (.of (AdjoinRoot (P))) :=
  (E).hom ≫ Spec.map (CommRingCat.ofHom (f))

/-- The finite square uses the ordinary Fourier phase morphism, with its
original Artin–Schreier parameter on the puncture. -/
theorem phaseReciprocalSquare : IsPullback (phaseReciprocalInclusion k ξ y x hx) (C).hom
    (Spec.algebraMap R (AdjoinRoot (P))) (Spec.algebraMap R W) := by
  apply (rootSquare (P) (P₁) (hP)).of_iso' (E) (.refl _) (.refl _) (.refl _)
  · exact (Category.comp_id _).symm
  · simpa only [Iso.refl_hom,Category.comp_id] using phaseOverlap_over (k := k) x (yW)
  · simp
  · simp

variable (n : ℕ) (card : Fintype.card k = n)
local notation "Pₙ" => infinityFinitePolynomial n ξ y

/-- Ring map of the open phase cover, also indexed by a specified power
of the residue characteristic. -/
def phaseReciprocalMap : AdjoinRoot (Pₙ) →+* Cover k (r) := by
  subst n
  exact (eqv).toRingEquiv.toRingHom.comp (f)

local notation "φ" => phaseReciprocalMap k ξ y x hx n card

omit [Nontrivial W] [Algebra k W] in
theorem phaseReciprocalMap_base (u : R) : (φ) (algebraMap R _ u) = algebraMap W _ (algebraMap R W u) := by
  subst n
  change (eqv) ((f) (AdjoinRoot.of (P) u)) = _
  rw [AdjoinRoot.map_of]
  exact (eqv).commutes _

omit [Nontrivial W] [Algebra k W] in
theorem phaseReciprocalMap_root : generator k (r) * (φ) (AdjoinRoot.root (Pₙ)) = 1 := by
  subst n
  change _ * (eqv) ((f) (AdjoinRoot.root (P))) = 1
  rw [AdjoinRoot.map_root]
  exact infinityInteriorCoverIso_root k x (yW)

theorem phaseReciprocalMap_square : IsPullback (Spec.map (CommRingCat.ofHom (φ))) (C).hom
    (Spec.algebraMap R (AdjoinRoot (Pₙ))) (Spec.algebraMap R W) := by
  subst n
  have h := phaseReciprocalSquare k ξ y x hx
  unfold phaseReciprocalInclusion at h
  change IsPullback (Spec.map _ ≫ Spec.map _) _ _ _ at h
  rw [← Spec.map_comp] at h
  exact h

variable [Nontrivial R] (p e : ℕ) [Fact p.Prime] [CharP R p] (two : 2 ≤ p^e)
    (size : Fintype.card k = p^e) (a : k) (c : R) (fro : c^(p^e) = c)
    (scalar : algebraMap R W c = algebraMap k W (-a))
local notation "ψ₀" => phaseReciprocalMap k ξ y x hx (p^e) size
local notation "Pq" => infinityFinitePolynomial (p^e) ξ y
local notation "d" => infinityFiniteDeck p e two c fro ξ y
local notation "σ" => (deck k (r) (-a)).val

include scalar in
omit [Nontrivial W] [Nontrivial R] in
/-- The compactifying deck map restricts to the inverse translation used
in the character projector, on the original phase cover itself. -/
theorem phaseReciprocalMap_inverseDeck : (ψ₀).comp (d).toRingEquiv.toRingHom = (σ).comp (ψ₀) := by
  apply AdjoinRoot.ringHom_ext
  · ext b
    change (ψ₀) ((d) (algebraMap R _ b)) = (σ) ((ψ₀) (algebraMap R _ b))
    rw [(d).commutes,phaseReciprocalMap_base]
    exact (DFunLike.congr_fun (deck k (r) (-a)).property _).symm
  · let t := AdjoinRoot.root (Pq)
    let z := generator k (r)
    let u := (ψ₀) t
    let v := (ψ₀) ((d) t)
    let b := algebraMap k (Cover k (r)) (-a)
    have zu : z*u=1 := phaseReciprocalMap_root k ξ y x hx _ size
    have moved := congrArg (σ) zu
    rw [map_mul,map_one] at moved
    change (σ) (generator k (r)) * (σ) u = 1 at moved
    rw [deck_generator] at moved
    have h := congrArg (ψ₀) (infinityFiniteTranslation_root p e two c fro ξ y)
    rw [map_mul,map_add,map_one,map_mul,phaseReciprocalMap_base,scalar,← IsScalarTower.algebraMap_apply k W] at h
    rw [← infinityFiniteDeck_toAlgHom] at h
    change v * (1+b*u) = u at h
    have inv : v*(z+b) = 1 := by linear_combination z*h - (v*b-1)*zu
    change v = (σ) u
    calc
      v = v*((z+b)*(σ) u) := by rw [show (z+b)*(σ) u=1 from moved,mul_one]
      _ = (σ) u := by rw [← mul_assoc,inv,one_mul]

end DimensionGrowth.Fourier
