/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedParameterLineShift
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactImageComposition
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactLineOpenParameters

/-! Adding one projective-line factor to a chosen compactification over a field. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleLinearHom
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K A : Type) [Field K] [CommRing A] [Algebra K A] {B : Scheme.{0}}
    {u : Spec (.of A) ⟶ B} (s : B ⟶ Spec (.of K)) (C : TauCeti.Compactification u)
    (hbase : u ≫ s = Spec.algebraMap K A)
local notation "T" => standardLineProjectiveCompactification K
local notation "W" => standardLineBaseCompactification K A (T)
local notation "g" => Spec.algebraMap K A
local notation "b" => C.p ≫ s
local notation "q" => pullback.snd (T).p (b)
local notation "a" => pullback.fst (T).p (g)

include hbase in
private theorem compactLine_over : C.j ≫ (b) = (g) := by
  rw [← Category.assoc,C.obj.ι_π,hbase]

/-- Open immersion of the projective line over the interior into the
projective line over the whole proper model. -/
def compactLineParameterOpen : (W).Xbar ⟶ pullback (T).p (b) :=
  pullback.lift (a) ((W).p ≫ C.j) (by
    rw [Category.assoc,compactLine_over K A s C hbase]
    exact pullback.condition)

local notation "i" => compactLineParameterOpen K A s C hbase

theorem compactLineParameterOpen_cartesian : IsPullback (W).p (i) C.j (q) := by
  apply IsPullback.flip
  have fst : (i) ≫ pullback.fst (T).p (b) = (a) := pullback.lift_fst ..
  have snd : (i) ≫ (q) = (W).p ≫ C.j := pullback.lift_snd ..
  apply IsPullback.of_right (h₁₂ := pullback.fst (T).p (b)) (h₂₂ := b) _ snd
    (IsPullback.of_hasPullback (T).p (b))
  rw [fst,compactLine_over K A s C hbase]
  exact IsPullback.of_hasPullback (T).p (g)

instance : IsOpenImmersion (i) := MorphismProperty.of_isPullback (compactLineParameterOpen_cartesian K A s C hbase) inferInstance
instance : QuasiCompact (i) := MorphismProperty.of_isPullback (compactLineParameterOpen_cartesian K A s C hbase) inferInstance

/-- A compactification of the original polynomial projection followed by
the given structure morphism, retaining its polynomial interior. -/
def compactLineOverModel : TauCeti.Compactification (standardCompactLineProjection A ≫ u) :=
  TauCeti.Compactification.ofHom ((W).j ≫ (i)) ((q) ≫ C.p) (by
    rw [Category.assoc, ← Category.assoc (i), (compactLineParameterOpen_cartesian K A s C hbase).w.symm, Category.assoc, C.obj.ι_π,
      ← Category.assoc, (W).obj.ι_π])

variable [IsAlgClosed K] [NeZero (2 : K)] [LocallyOfFiniteType (Spec.algebraMap K A)]
    (prec : ℕ) {Λ : Type} [CommRing Λ] [Algebra (ZMod (2^prec)) Λ] [Finite Λ]
local notation "M" => ModuleCat.{0} Λ
local notation "E" v:arg => extensionByZero v Λ
local notation "pf" v:arg => EtaleBaseChange.push v Λ
local notation "Sh" X:arg => CategoryTheory.Sheaf (Scheme.smallEtaleTopology X) (ModuleCat.{0} Λ)
local notation "π" => standardCompactLineProjection A

/-- Along the new proper projection, the twice-extended interior line has
the previous extended coefficient as its whole image in degree two. -/
@[no_expose] def compactLineOverModel_firstShift
    (G : Sh (Spec (.of A))) (hG : IsEtaleModuleLine G) :
    (relativeImage (q) Λ).obj ((E (i)).obj ((E (W).j).obj ((arithmeticPullback (π) M).obj G))) ≅
      (DerivedCategory.Plus.singleFunctor (Sh C.Xbar) 2).obj ((E C.j).obj G) := by
  apply Nonempty.some
  let F := (E (W).j).obj ((arithmeticPullback (π) M).obj G)
  obtain ⟨O,D,hO,hD,cov⟩ := projectiveLine_relativeCharts K (b) (IsPullback.of_hasPullback (T).p (b))
  constructor
  have ann : ((2^prec : ℕ) : Λ) = 0 := by
    rw [← map_natCast (algebraMap (ZMod (2^prec)) Λ), ZMod.natCast_self, map_zero]
  let cmp (d : ℕ) := properTwoChartHigher_extension (compactLineParameterOpen_cartesian K A s C hbase)
    O D cov (2^prec) ann F d
  let shift := affineParameterLineCompactShift K prec A G hG
  let R (d : ℕ) := DerivedCategory.Plus.homologyFunctor (Sh (Spec (.of A))) d
  let e (d : ℕ) := (Deligne.boundedRightDerivedIso (pf (W).p) F d).symm ≪≫ (R d).mapIso shift
  let top := e 2 ≪≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 2).app G
  apply boundedRightDerived_single (pf (q)) _ 2 (cmp 2 ≪≫ (E C.j).mapIso top)
  intro d hd
  let L := (DerivedCategory.Plus.singleFunctor (Sh (Spec (.of A))) 2).obj G
  have z : IsZero ((R d).obj L) := by
    by_cases less : d < 2
    · exact DerivedCategory.Plus.isZero_homology_of_isGE L 2 d (by omega)
    · exact DerivedCategory.Plus.isZero_homology_of_isLE L 2 d (by omega)
  exact ((E C.j).map_isZero (z.of_iso (e d))).of_iso (cmp d)

/-- Adding a polynomial coordinate raises the concentration degree by two
for the composite compactification over the original parameter scheme. -/
@[no_expose] def compactLineOverModel_shift
    (G : Sh B) (hG : IsEtaleModuleLine G) (d : ℕ)
    (prev : (chartCompactImage C Λ).obj ((arithmeticPullback u M).obj G) ≅
      (DerivedCategory.Plus.singleFunctor (Sh B) d).obj G) :
    (chartCompactImage (compactLineOverModel K A s C hbase) Λ).obj
        ((arithmeticPullback ((π) ≫ u) M).obj G) ≅
      (DerivedCategory.Plus.singleFunctor (Sh B) (d+2 : ℕ)).obj G := by
  let P := (arithmeticPullback u M).obj G
  let F := (arithmeticPullback (π) M).obj P
  let L := (E C.j).obj P
  let c := (E ((W).j ≫ (i))).mapIso ((arithmeticPullbackComp M (π) u).app G) ≪≫
    (compactOpenExtensionComp (W).j (i) Λ).symm.app F
  let first := compactLineOverModel_firstShift K A s C hbase prec P
    (arithmeticPullback_locallyConstant M u G hG)
  exact (relativeImage ((q) ≫ C.p) Λ).mapIso c ≪≫
    compactParameterCompositeShift (q) C.p Λ _ L G 2 d first prev

end DimensionGrowth.EndpointOrthogonality
