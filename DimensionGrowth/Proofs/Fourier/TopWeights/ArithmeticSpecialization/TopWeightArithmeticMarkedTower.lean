/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightArithmeticSelectorFibres
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFamilyPrincipal
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphWeightedTower
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneCutRootTransport

/-! The integral signed tower on the arithmetic principal parameter chart.
Its restriction at an arithmetic parameter compares on the field of that
parameter, before taking compact cohomology and Frobenius. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.Deligne
open DimensionGrowth.Fourier BettiPhaseGraph BettiIncidenceBaseChange EtaleCompactSections
  EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {K E : Type} [Field K] [Field E] [Algebra K E] {p : ℕ}
    (I : Ideal (Poly K p)) (g : Poly K p)
local notation "Loc" => Localization.Away (Ideal.Quotient.mk I g)
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "coords" a:arg => (principalPolynomialPointsEquiv (F:=K) (L:=E) (n:=p) I g (a)).val

/-- Read the parameter variables on the principal chart and keep the
fibre coordinates as polynomial variables. -/
@[expose] def principalGraphCoordinateMap (m : ℕ) : Poly K (p+m) →+* Poly (Loc) m :=
  (MvPolynomial.map ((algebraMap (Poly K p ⧸ I) (Loc)).comp (Ideal.Quotient.mk I))).comp (jointAsFibre K p m)

theorem principalGraphCoordinateMap_eval (m : ℕ) (a : (Loc) →ₐ[K] E) :
    (MvPolynomial.map a.toRingHom).comp (principalGraphCoordinateMap I g m) =
      jointParameterEvaluation (K:=K) m (coords a) := by
  apply RingHom.ext
  intro P
  change MvPolynomial.map a.toRingHom (MvPolynomial.map _ _) = MvPolynomial.map _ _
  rw [MvPolynomial.map_map]
  exact congrArg (fun h : Poly K p →+* E ↦ MvPolynomial.map h (jointAsFibre K p m P))
    (RingHom.ext (principalPolynomialPointsEquiv_eval I g a))

/-- Read the principal chart's relative tree at the specified arithmetic
point. The right side specializes the original joint selector. -/
theorem principalGraphTree_fibre (m : ℕ) (a : (Loc) →ₐ[K] E)
    (T : OpenClosedCut (Spec (.of (Poly K (p+m))))) :
    (T.pull (sp (principalGraphCoordinateMap I g m))).pull (sp (MvPolynomial.map (σ:=Fin m) a.toRingHom)) =
      T.pull (sp (jointParameterEvaluation (K:=K) m (coords a))) := by
  rw [OpenClosedCut.pull_comp,← Spec.map_comp]
  exact congrArg T.pull (congrArg Spec.map (CommRingCat.hom_ext (principalGraphCoordinateMap_eval I g m a)))

section Marked
variable {S B : Type} [CommRing S] [CommRing B] {m : ℕ} (w : Fin m) (φ : S →+* B)
    (T : OpenClosedCut (Spec (.of (Poly S m)))) (U : OpenClosedCut (Spec (.of (Poly B m))))
local notation "chart" F:arg => markedChartRing F w
local notation "coord" F:arg j:arg => algebraMap (Poly F m) (chart F) (X j)
local notation "map₀" => markedChartBaseChange w φ
local notation "source" => T.pull (markedChartOpen S w)
local notation "target" => U.pull (markedChartOpen B w)

theorem markedSelector_specialization (fibre : T.pull (sp (MvPolynomial.map φ)) = U) :
    (source).pull (sp (map₀)) = target := by
  have square : sp (map₀) ≫ markedChartOpen S w = markedChartOpen B w ≫ sp (MvPolynomial.map φ) :=
    (principalChartMap_isPullback (MvPolynomial.map φ)
    (X w) (X w) (MvPolynomial.map_X φ w)).w
  rw [OpenClosedCut.pull_comp,square,← OpenClosedCut.pull_comp,fibre]

variable {k : Type} [Field k] [Fintype k] [Algebra k S] [Algebra k B]
    [Nontrivial (markedChartRing S w)] [Nontrivial (markedChartRing B w)] [IsNoetherian (Spec (.of (markedChartRing B w)))]
    (base : ∀ c : k, φ (algebraMap k S c) = algebraMap k B c) (v : Fin m)
    (et : Algebra.Etale (markedChartRing S w) (KummerSign.Cover (algebraMap (Poly S m) (markedChartRing S w) (X w))))
    (et' : Algebra.Etale (markedChartRing B w) (KummerSign.Cover (algebraMap (Poly B m) (markedChartRing B w) (X w))))
local notation "Λ" => Integral k
local notation "raw" F:arg h:arg => signedTower (k:=k) (coord F v) (coord F w) h
local notation "ground" F:arg => ((algebraMap F (chart F)).comp (algebraMap k F)).toAlgebra

include base in
/-- One isomorphism of integral coefficient diagrams compares both
distinguished coordinates and all transition maps on the arithmetic fibre. -/
def markedSignedTower_specializationIso (fibre : T.pull (sp (MvPolynomial.map φ)) = U) :
    letI := ground S
    letI := ground B
    (raw S et) ⋙ (source).selector (Λ) ⋙ arithmeticPullback (sp (map₀)) (ModuleCat.{0} (Λ)) ≅
      (raw B et') ⋙ (target).selector (Λ) := by
  letI := ground S
  letI := ground B
  have var (j : Fin m) : (map₀) (coord S j) = coord B j := by
    rw [markedChartBaseChange,principalChartMap_apply,map_X]
  have comm (c : k) : (map₀) (algebraMap k (chart S) c) = algebraMap k (chart B) c := by
    change (map₀) (algebraMap (Poly S m) _ (C (algebraMap k S c))) =
      algebraMap (Poly B m) _ (C (algebraMap k B c))
    rw [markedChartBaseChange,principalChartMap_apply,map_C,base]
  let eq := markedSelector_specialization w φ T U fibre
  exact cutCoefficientTowerIso (signedTower_baseChange (k:=k) (map₀) comm _ _ _ _ (var v) (var w) et et')
    ((source).selectorBaseChange (sp (map₀)) (Λ) ≪≫
      Functor.isoWhiskerLeft _ (eqToIso (congrArg (fun t ↦ t.selector (Λ)) eq)))

end Marked
end DimensionGrowth.Deligne
