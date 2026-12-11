/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineGeometricBase
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineFieldImage

/-! After restriction to any algebraically closed parameter field, the compact
extension of the normalized character on the chosen projective model has zero
higher direct images. This computes the geometric fibre itself even when the
parameter field has positive transcendence degree. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "T" F:arg => standardLineProjectiveCompactification F

theorem standardLineProjective_chart_of_commRing (F : Type) [CommRing F] : (T F).j = parameterLineChart F := by
  let A := Localization.Away (1 : Polynomial F)
  let e := (IsLocalization.atOne (Polynomial F) A).symm
  let s := Spec.map (CommRingCat.ofHom e.toRingHom)
  have w : s ≫ parameterInclusion (1 : Polynomial F) = 𝟙 _ := by
    rw [parameterInclusion, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun x ↦ e.commutes x)
  change s ≫ parameterInclusion (1 : Polynomial F) ≫ _ = _
  rw [← Category.assoc, w, Category.id_comp]

variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
variable {k Λ : Type} [Field k] [Fintype k] [Algebra k K] [Algebra k Ω] [IsScalarTower k K Ω]
local notation "L" A:arg => characterSheaf (X : Polynomial A) (finiteEtale_fibre k (Polynomial A) X).1
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap K Ω))
local notation "i" => projectiveFieldMap (algebraMap K Ω)

section
variable [CommRing Λ] (ψ : AddChar k Λ)
local notation "M" => ModuleCat.{0} Λ

/-- The geometric restriction of the compactified character is the character
extended by zero into the explicit projective line over the new field. -/
def standardLineFieldCompactPullback :
    (arithmeticPullback (i) M).obj ((extensionByZero (T K).j Λ).obj ((L K) ψ)) ≅
      (extensionByZero (T Ω).j Λ).obj ((L Ω) ψ) := by
  have q : IsPullback (affineFieldMap (algebraMap K Ω)) (T Ω).j (T K).j (i) := by
    rw [standardLineProjective_chart_of_commRing, standardLineProjective_chart_of_commRing]
    exact projectiveFieldMap_polynomialChart_cartesian _ false
  let φ := Polynomial.mapRingHom (algebraMap K Ω)
  have over (x : k) : φ (algebraMap k (Polynomial K) x) = algebraMap k (Polynomial Ω) x := by
    change Polynomial.map (algebraMap K Ω) (Polynomial.C (algebraMap k K x)) = Polynomial.C (algebraMap k Ω x)
    rw [Polynomial.map_C, IsScalarTower.algebraMap_apply k K Ω]
  exact (extensionByZeroArithmeticIso q Λ).app _ ≪≫
    (extensionByZero (T Ω).j Λ).mapIso (characterPullback ψ φ over _ _ (Polynomial.map_X _))

end
variable [IsAlgClosed Ω] [NeZero (2 : Ω)] [Field Λ] [Finite Λ] [CharP Λ 2]
  (ψ : AddChar k Λ) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "M" => ModuleCat.{0} Λ
include odd nt

/-- Vanishing on any cartesian presentation of a geometric fibre of the
compactified standard line. The smaller field need not be algebraically closed. -/
theorem standardLineGeometricHigher_isZero {V : Scheme.{0}} {a : V ⟶ (T K).Xbar}
    {p : V ⟶ Spec (.of Ω)} (q : IsPullback a p (T K).p (g)) (d : ℕ) :
    IsZero (((EtaleBaseChange.push p Λ).rightDerived d).obj ((arithmeticPullback a M).obj
      ((extensionByZero (T K).j Λ).obj ((L K) ψ)))) := by
  let q₀ : IsPullback (i) (T Ω).p (T K).p (g) := projectiveFieldMap_cartesian
  let e := q.isoIsPullback _ _ q₀
  have ep : e.hom ≫ (T Ω).p = p := q.isoIsPullback_hom_snd _ _ q₀
  have ea : e.hom ≫ (i) = a := q.isoIsPullback_hom_fst _ _ q₀
  have vertical : IsPullback p e.hom (𝟙 _) (T Ω).p :=
    IsPullback.of_vert_isIso ⟨(Category.comp_id p).trans ep.symm⟩
  let E := (extensionByZero (T K).j Λ).obj ((L K) ψ)
  let G := (arithmeticPullback (i) M).obj E
  let eqG := standardLineFieldCompactPullback K Ω ψ
  have van : IsZero (((EtaleBaseChange.push (T Ω).p Λ).rightDerived d).obj G) :=
    (standardLineProjective_higher_isZero Ω k ψ odd nt d).of_iso
      (((EtaleBaseChange.push (T Ω).p Λ).rightDerived d).mapIso eqG)
  let c := ((arithmeticPullbackComp M e.hom (i)).app E).symm ≪≫
    (eqToIso (congrArg (fun h ↦ (arithmeticPullback h M).obj E) ea))
  exact (((arithmeticPullback (𝟙 _) M).map_isZero van).of_iso
    ((etaleParameterHigherIso vertical Λ d).app G).symm).of_iso
      (((EtaleBaseChange.push p Λ).rightDerived d).mapIso c).symm

/-- In particular, every algebraically closed extension is an unconditional
parameter for the projective compactification pulled back from the smaller field. -/
theorem standardLineProjective_fieldExtensionHigher_isZero (d : ℕ) :
    let W := standardLineBaseCompactification K Ω (T K)
    IsZero (((EtaleBaseChange.push W.p Λ).rightDerived d).obj
      ((extensionByZero W.j Λ).obj ((L Ω) ψ))) :=
  (standardLineGeometricHigher_isZero K Ω ψ odd nt (IsPullback.of_hasPullback (T K).p (g)) d).of_iso
    (((EtaleBaseChange.push _ Λ).rightDerived d).mapIso (standardLineCompactPullback K Ω (T K) ψ)).symm

/-- For an extension of algebraically closed fields of characteristic different
from two, the projective-line base-change map for the nontrivial binary-coefficient
character is an isomorphism in every cohomological degree. -/
theorem standardLineProjective_fieldExtensionComparison_isIso [IsAlgClosed K] [NeZero (2 : K)] (d : ℕ) :
    IsIso (standardLineHigherComparison K Ω (T K) ψ d) :=
  IsZero.isIso ((arithmeticPullback (g) M).map_isZero
    (standardLineProjective_higher_isZero K k ψ odd nt d))
    (standardLineProjective_fieldExtensionHigher_isZero K Ω ψ odd nt d) _

end DimensionGrowth.EndpointOrthogonality
