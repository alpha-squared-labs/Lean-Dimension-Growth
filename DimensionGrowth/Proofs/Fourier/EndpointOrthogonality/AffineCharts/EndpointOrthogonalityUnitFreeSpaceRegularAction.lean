/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityUnitParameterAugmentation
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityParameterShiftScalars
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityUnitFreeSpaceVanishing

/-! The full regular coefficient action on a unit chart after integrating
every free variable. The compactification is independent of the precision. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleBaseChange ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    {B : Scheme.{0}} {u : Spec (.of A) ⟶ B} (s : B ⟶ Spec (.of k))
    (C : TauCeti.Compactification u) (hbase : u ≫ s = Spec.algebraMap k A) (odd : ringChar k ≠ 2)
    (n : ℕ)
local notation "T" => standardLineProjectiveCompactification k
local notation "W" => standardLineBaseCompactification k A (T)
local notation "q" => pullback.snd (T).p (C.p ≫ s)
local notation "i" => compactLineParameterOpen k A s C hbase
local notation "V" => compactLineOverModel k A s C hbase
local notation "R" => ZMod (2^n)
local notation "L" => Level k n
local notation "χ" => universal k (R)
local notation "F" => characterSheaf (X : Polynomial A) (finiteEtale_fibre k (Polynomial A) X).1 (χ)
local notation "E" v:arg => extensionByZero v (L)
local notation "H" d:arg => (chartCompactHigherImage (W) (L) d).obj (F)
include odd in
/-- On any compactification of the remaining parameters, the compact images
of the normalized unit phase have trivial additive group action in all degrees. -/
theorem regularUnitOverModel_scalar (a : k) (d : ℕ) :
    (χ) a • 𝟙 ((chartCompactHigherImage (V) (L) d).obj (F)) = 𝟙 _ := by
  obtain ⟨O,D,_,_,cov⟩ := projectiveLine_relativeCharts k (C.p ≫ s) (IsPullback.of_hasPullback (T).p (C.p ≫ s))
  have ann : ((2^n : ℕ) : (L)) = 0 := by rw [← map_natCast (algebraMap (R) (L)), ZMod.natCast_self, map_zero]
  let G := (E (W).j).obj (F)
  let J := (E ((W).j ≫ (i))).obj (F)
  let L' := (E C.j).obj (H 2)
  let ext := (compactOpenExtensionComp (W).j (i) (L)).symm.app (F)
  let cmp (b : ℕ) := ((push (q) (L)).rightDerived b).mapIso ext ≪≫
    properTwoChartHigher_extension (compactLineParameterOpen_cartesian k A s C hbase) O D cov (2^n) ann G b
  let h := boundedRightDerived_single (push (q) (L)) J 2 (cmp 2) (fun b hb ↦
    ((E C.j).map_isZero (regularUnitParameter_off k A odd n b hb)).of_iso (cmp b))
  have fixed : (χ) a • 𝟙 L' = 𝟙 _ := by
    change (χ) a • 𝟙 ((E C.j).obj (H 2)) = 𝟙 _
    rw [← extensionByZero_smul_identity, regularUnitParameter_scalar k A odd n a, (E C.j).map_id]
  exact compactParameterComposite_scalar (q) C.p J L' 2 h _ fixed d

end DimensionGrowth.EndpointOrthogonality

namespace DimensionGrowth.EndpointOrthogonality
/-- Conjugation by a module-linear isomorphism preserves a scalar identity. -/
theorem fixedScalarUnderIso {L : Type} [CommRing L] {C : Type*} [Category* C]
    [Preadditive C] [Linear L C] {P Q : C} (e : P ≅ Q) (r : L)
    (fix : r • 𝟙 P = 𝟙 P) : r • 𝟙 Q = 𝟙 Q := by
  apply (cancel_epi e.hom).mp
  rw [Linear.comp_smul, Category.comp_id, ← Category.id_comp e.hom, ← Linear.smul_comp, fix]
open EtaleCompactSections EtaleBaseChange in
private theorem compactInterior_fixed {X Y B : Scheme.{0}} {p : X ⟶ B} {v : Y ⟶ B}
    (V : TauCeti.Compactification p) (θ : Y ⟶ X) [IsIso θ] (w : θ ≫ p = v)
    {L : Type} [CommRing L] {F : Sheaf X.smallEtaleTopology (ModuleCat.{0} L)}
    {G : Sheaf Y.smallEtaleTopology (ModuleCat.{0} L)} (d : ℕ) (r : L)
    (α : (arithmeticPullback θ (ModuleCat.{0} L)).obj F ≅ G)
    (fixed : r • 𝟙 ((chartCompactHigherImage V L d).obj F) = 𝟙 _) :
    r • 𝟙 ((chartCompactHigherImage (V.precomp θ w) L d).obj G) = 𝟙 _ := by
  let c := compactInteriorIso V θ w L F ≪≫ (extensionByZero (V.precomp θ w).j L).mapIso α
  exact fixedScalarUnderIso (((push V.p L).rightDerived d).mapIso c) r fixed
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients in
/-- Group elements act identically on every finite level of the compact
phase diagram, with a fixed compactification for all indices. -/
def RegularPhaseFixed {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    (t : A) {B : Scheme.{0}} {v : Spec (.of A) ⟶ B} (C : TauCeti.Compactification v) : Prop :=
  ∀ (b d : ℕ) (z : k), universal k (ZMod (2^b)) z •
    𝟙 ((chartCompactHigherImage C (Level k b) d).obj (levelSheaf t (finiteEtale_fibre k A t).1 b)) = 𝟙 _

end DimensionGrowth.EndpointOrthogonality

namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections EtaleBaseChange ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard chartCoefficientAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t)
    (h l : Vec k n) (D : Chart (Alg k) (t+2)) (odd : ringChar k ≠ 2) (i : Fin f)
local notation "U" => unitChart D (E.freeCoefficientPolynomial h l) i
local notation "R" => chartRing (U)
local notation "I" => {j : Fin f // j≠i}
local notation "S" => MvPolynomial (I) (R)
local notation "u" => Spec.map (CommRingCat.ofHom (MvPolynomial.C : (R) →+* (S)))
local notation "s" => Spec.algebraMap k (R)
local notation "π" => standardCompactLineProjection (S)
local notation "v" => freeChartProjection (U) f
local notation "L" b:arg => Level k b
local notation "χ" b:arg => universal k (ZMod (2^b))
private def unitCoordinateCharacter [Nontrivial (R)] (e : Polynomial (S) ≃+* Poly (R) f)
    (coeff : ∀ y : S, e (Polynomial.C y) = (freePivotEquiv (A := (R)) i).symm (Polynomial.C y))
    (gen : e Polynomial.X = MvPolynomial.map (chartMap (U)) (E.freeVariablePolynomial h l))
    {L' : Type} [CommRing L'] (ψ : AddChar k L') :
    (arithmeticPullback (Spec.map (CommRingCat.ofHom e.toRingHom)) (ModuleCat.{0} L')).obj
      (characterSheaf Polynomial.X (finiteEtale_fibre k (Polynomial (S)) Polynomial.X).1 ψ) ≅
      E.freeChartCharacter h l (U) L' ψ := by
  apply Nonempty.some
  obtain ⟨e',coeff',gen',w⟩ := E.unitChart_characterPullback h l D ψ i
  have equal : e' = e := by
    apply RingEquiv.toRingHom_injective
    apply Polynomial.ringHom_ext
    · exact fun y ↦ (coeff' y).trans (coeff y).symm
    · exact gen'.trans gen.symm
  subst e'
  exact w

include odd in
/-- A single compactification of the original unit chart serves its whole
regular coefficient tower. Every group-ring basis element fixes each compact
higher image, in every degree and every binary precision. -/
theorem unitChart_freeSpaceRegular_action [Nontrivial (R)] :
    ∃ C : TauCeti.Compactification (v), RegularPhaseFixed (k := k)
      (MvPolynomial.map (chartMap (U)) (E.freeVariablePolynomial h l)) C := by
  obtain ⟨e,coeff,gen,_⟩ := E.unitChart_characterPullback h l D (1 : AddChar k (ZMod 2)) i
  let a : CommRingCat.of (Polynomial (S)) ⟶ CommRingCat.of (Poly (R) f) := CommRingCat.ofHom e.toRingHom
  let θ := Spec.map a
  have : IsIso a := (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  have : IsIso θ := inferInstanceAs (IsIso (Spec.map a))
  have w : θ ≫ (π) ≫ (u) = (v) := by
    change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦
      (coeff (MvPolynomial.C x)).trans ((freePivotEquiv (A := (R)) i).symm.commutes x)))
  let C := polynomialIndexCompactification (R) (I)
  have base : (u) ≫ (s) = Spec.algebraMap k (S) := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq k (R) (S)).symm)
  let V := compactLineOverModel k (S) (s) C base
  let V' := V.precomp θ w
  refine ⟨V',?_⟩
  intro b d z
  let α := E.unitCoordinateCharacter h l D i e coeff gen (χ b)
  exact compactInterior_fixed V θ w d ((χ b) z) α (regularUnitOverModel_scalar (s) C base odd b z d)

end DimensionGrowth.Endpoint
