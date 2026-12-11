/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSingularResidualCompactFour
import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.RatioBinaryLineCompactRank
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierIterationGeometry

/-! Transfer the top residual vanishing from the product model to the
actual zero section of the multiplier, with its scheme-theoretic ideal. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Algebra.TensorProduct MvPolynomial
open scoped TensorProduct
namespace DimensionGrowth.CubicRatio
open RatioChart RatioLeray EndpointOrthogonality BettiPhaseGraph EllipticArtinSchreier EtaleCompactSections EtaleLinearHom
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 45000
local notation "sp" φ:arg => Spec.map (CommRingCat.ofHom φ)

private theorem moveCompact {k A B Λ : Type} [Field k] [Fintype k] [CommRing A] [CommRing B] [CommRing Λ]
    [Algebra k A] [Algebra k B] (χ : AddChar k Λ) (h : A ≃+* B) (base : ∀ x, h (algebraMap k A x) = algebraMap k B x)
    (r : A) (b : B) (eq : h r = b) {X : Scheme.{0}} (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
    [IsIso (sp h.toRingHom)] (d : ℕ)
    (zero : IsZero ((fourierCompactModuleFunctor ((sp h.toRingHom) ≫ j) Λ d).obj
      (ArtinSchreierTwist.characterSheaf b (Stacks.ArtinSchreier.etale_ring k b) χ))) :
    IsZero ((fourierCompactModuleFunctor j Λ d).obj (ArtinSchreierTwist.characterSheaf r (Stacks.ArtinSchreier.etale_ring k r) χ)) := by
  let M := ArtinSchreierTwist.characterSheaf r (Stacks.ArtinSchreier.etale_ring k r) χ
  let N := ArtinSchreierTwist.characterSheaf b (Stacks.ArtinSchreier.etale_ring k b) χ
  cases subsingleton_or_nontrivial A with
  | inl emp =>
    have : IsEmpty (Spec (.of A)) := inferInstanceAs (IsEmpty (PrimeSpectrum A))
    exact (fourierCompactModuleFunctor j Λ d).map_isZero (geometricStalks_conservative.isZero_iff.mpr (fun x ↦ isEmptyElim x))
  | inr ne =>
    have : Nontrivial B := h.symm.toRingHom.domain_nontrivial
    let e := asIso (sp h.toRingHom)
    let t : ModSheaf (Spec (.of A)) Λ ⥤ _ := Functor.const (ℕᵒᵖ)
    let a := EndpointOrthogonality.characterPullback χ h.toRingHom base r b eq
    let cmp : t.obj M ⋙ arithmeticPullback e.hom (ModuleCat.{0} Λ) ≅ (Functor.const (ℕᵒᵖ)).obj N :=
      NatIso.ofComponents (fun _ ↦ a) (fun _ ↦ by simp [t])
    exact zero.of_iso ((compactChartDiagramIso e j Λ (t.obj M) _ cmp d).app (op 0))

variable {k K : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K] [Algebra k K] [NeZero (2:K)]
    (U κ : K) (u : U ≠ 0) (nk : κ ≠ 0) (Q H : Poly K 2) (s : K)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (hk : ringChar k ≠ 2) (nt : ψ ≠ 1) (n : ℕ)
local notation "S" => ratioTorusSource U true
local notation "I" => Ideal.span ({Q+C s} : Set (Poly K 2))
local notation "B" => Poly K 2 ⧸ (I)
local notation "P" => (S) ⊗[K] (B)
local notation "c" => algebraMap K (S)
local notation "v" => (lambda U true:S)
local notation "lift" x:arg => MvPolynomial.map (c) x
local notation "J" => Ideal.span ({C (v) * lift (Q + C s)} : Set (Poly (S) 2))
local notation "Z" => Poly (S) 2 ⧸ (J)
local notation "z" => DFunLike.coe (Ideal.Quotient.mk (J)) (C (v) * lift H - C ((c) κ * rho U true))
local notation "L" => characterOrderLevel ι ψ (n+1)
local notation "χ" => orderTraceCharacterLevel ι ψ k (n+1)
local notation "pr" => Spec.map (CommRingCat.ofHom (includeRight (R:=K) (A:=(S)) («B»:=(B))).toRingHom)

include u nk hk nt in
/-- In the actual unreduced quotient the residual degree four vanishes
at every positive precision for nonzero κ. -/
theorem singularConic_levelCompactFour [Algebra k (Z)]
    (ground : ∀ x : k, DFunLike.coe (algebraMap k (Z)) x = DFunLike.coe (algebraMap K (Z)) (algebraMap k K x))
    (hom : Q.IsHomogeneous 2) (nz : Q ≠ 0)
    (D : TauCeti.Compactification (Spec.algebraMap K (Z))) :
    IsZero ((fourierCompactModuleFunctor D.j (L) 4).obj
      (ArtinSchreierTwist.characterSheaf (z) (Stacks.ArtinSchreier.etale_ring k (z)) (χ))) := by
  let : CommRing (S) := inferInstance
  let : CommRing (B) := inferInstance
  let : CommRing (P) := inferInstance
  let : CommRing (Z) := inferInstance
  let e := (singularConic_levelProduct U Q s).symm
  let h : (Z) ≃+* (P) := e.toRingEquiv
  let t : Spec (.of (P)) ⟶ Spec (.of (Z)) := Spec.map (CommRingCat.ofHom (R:=(Z)) («S»:=(P)) h.toRingHom)
  have : IsIso (CommRingCat.ofHom (R:=(Z)) («S»:=(P)) h.toRingHom) := (ConcreteCategory.isIso_iff_bijective _).mpr h.bijective
  let : Algebra k (P) := ((algebraMap K (P)).comp (algebraMap k K)).toAlgebra
  have scal (a : K) : h (DFunLike.coe (algebraMap K (Z)) a) = DFunLike.coe (algebraMap K (P)) a := by
    rw [IsScalarTower.algebraMap_apply K (S) (Z)]
    exact (e.commutes ((c) a)).trans (by
      change (algebraMap (S) (S) ((c) a) ⊗ₜ[K] (1:B)) = ((c) a ⊗ₜ[K] (1:B))
      rfl)
  let b := DFunLike.coe (Ideal.Quotient.mk (I)) H
  let phase := ((v) ⊗ₜ[K] b) - (((c) κ * rho U true) ⊗ₜ[K] (1:B))
  have eq : h (z) = phase := (congrArg e (singularConic_levelProduct_residual U Q H s κ)).symm.trans (e.apply_symm_apply phase)
  have ht : IsIso t := inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom (R:=(Z)) («S»:=(P)) h.toRingHom)))
  have groundMap (x : k) : h (DFunLike.coe (algebraMap k (Z)) x) = DFunLike.coe (algebraMap k (P)) x :=
    (congrArg (fun t : Z ↦ h t) (ground x)).trans (scal _)
  have opn : IsOpenImmersion D.j := ((TauCeti.compactificationProperty_iff _ _).mp D.property).1
  let tr₁ := @moveCompact k (Z) (P) (L) _ _ _ _ _ _ _ (χ) h groundMap (z) phase eq
  let trans := @tr₁ D.Xbar D.j opn ht 4
  apply trans
  have ft : Algebra.FiniteType K (S) := by
    have : Algebra.FiniteType K (RatioChart.Chart (denom U true)) :=
      Algebra.FiniteType.trans («S»:=Polynomial K) inferInstance inferInstance
    exact Algebra.FiniteType.of_surjective (conicEquiv U u).symm.toAlgHom (conicEquiv U u).symm.surjective
  have : Algebra.FiniteType K (B) := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K _) Ideal.Quotient.mk_surjective
  let g := Spec.algebraMap K (B)
  have : LocallyOfFiniteType g := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : LocallyOfFiniteType (pr) := by
    have fib := (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct K (S) (B)))
    apply MorphismProperty.of_isPullback («P»:=@LocallyOfFiniteType) fib
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr ft)
  let j₁ : CompactificationOf (Over.mk (pr)) := Nonempty.some IsCofiltered.nonempty
  let j₂ : CompactificationOf (Over.mk g) := Nonempty.some IsCofiltered.nonempty
  let C₁ := TauCeti.Compactification.ofHom j₁.immersion j₁.toBase j₁.obj.hom.w
  let C₂ := TauCeti.Compactification.ofHom j₂.immersion j₂.toBase j₂.obj.hom.w
  have fac : t ≫ Spec.algebraMap K (Z) = (pr) ≫ g := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [←Spec.map_comp,←Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact (scal a).trans ((includeRight (R:=K) (A:=(S)) («B»:=(B))).commutes a).symm
  let C₀ := TauCeti.Compactification.ofHom (t ≫ D.j) D.p (by rw [Category.assoc,D.obj.ι_π,fac])
  exact singularConic_residualCompactFour U κ u nk b ι ψ hk nt n (fun _ ↦ rfl)
    (singularConic_binaryLevelDimension Q hom nz s) C₁ C₂ C₀

end DimensionGrowth.CubicRatio
