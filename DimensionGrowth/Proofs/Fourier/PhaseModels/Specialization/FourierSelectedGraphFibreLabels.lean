/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleSignedLissityWitness
import all DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleSignedLissityWitness
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFamilyPrincipal
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedArithmeticChart
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneCanonicalCutSupport

/-! Geometric points of the actual relative unit chart, with their
original graph coordinates and the specialization of its entire selector. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.Fourier
open BettiPhaseGraph BettiIncidenceBaseChange Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] {d : ℕ} (j : Fin d)
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "L" S:arg => markedChartRing S j
local notation "loc₀" S:arg => algebraMap (Poly S d) (L S)

private theorem evalAtPoint (x : Vec K d) :
    (sp (eval x)) (default : Spec (.of K)) = CurveMarkedIdeal.parameterPoint (aeval x) := by
  apply PrimeSpectrum.ext
  ext f
  change eval x f ∈ (default : Spec (.of K)).asIdeal ↔ aeval x f=0
  rw [(default : Spec (.of K)).asIdeal.eq_bot_of_prime,Ideal.mem_bot,aeval_eq_eval]

private def unitPoint (x : Vec K d) (nz : x j ≠ 0) : L K →ₐ[K] K :=
  signedCoordinatePoints j K ⟨x,nz⟩

private theorem unitPoint_val (x : Vec K d) (nz : x j ≠ 0) (f : Poly K d) :
    unitPoint j x nz ((loc₀ K) f) = eval x f := by
  have hu : IsUnit ((aeval x : Poly K d →ₐ[K] K).toRingHom (X j)) := by simpa using isUnit_iff_ne_zero.mpr nz
  exact (IsLocalization.Away.lift_eq (S:=L K) (g:=(aeval x).toRingHom) (X j) hu f).trans rfl

private theorem unitPoint_open (x : Vec K d) (nz : x j ≠ 0) :
    sp (unitPoint j x nz).toRingHom ≫ markedChartOpen K j = sp (eval x) := by
  rw [markedChartOpen,Spec.algebraMap,←Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (unitPoint_val j x nz)))

private theorem geometricSectionCoords {V : Scheme.{0}} (g : V ⟶ Spec (.of (Poly K d))) (w : Spec (.of K) ⟶ V)
    (scalars : (w ≫ g) ≫ Spec.algebraMap K (Poly K d) = 𝟙 _) :
    ∃ x : Vec K d,w ≫ g=sp (eval x) := by
  let a := (Spec.preimage (w ≫ g)).hom
  have ea : sp a=w ≫ g := Spec.map_preimage _
  have sc : a.comp C=RingHom.id K := by
    rw [←ea,Spec.algebraMap,←Spec.map_comp,← Spec.map_id] at scalars
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective scalars)
  refine ⟨fun i ↦ a (X i),ea.symm.trans (congrArg Spec.map (CommRingCat.hom_ext ?_))⟩
  apply MvPolynomial.ringHom_ext
  · intro b; exact (RingHom.congr_fun sc b).trans (eval_C ..).symm
  · intro i; exact (eval_X (f:=fun i : Fin d ↦ a (X i)) i).symm

section Fibre
variable {k S : Type} [Field k] [CommRing S] [Algebra k S] {p n : ℕ}
local notation "Ω" => Alg k
local notation "a₀" => ((0 : Fin 2).natAdd n)
local notation "a₁" => ((1 : Fin 2).natAdd n)
local notation "chart" R:arg => markedChartRing R (a₁)
local notation "coord" R:arg i:arg => algebraMap (Poly R (n+2)) (chart R) (X i)
local notation "f₀" => markedChartStructure S (a₁)

/-- The true cartesian fibre labels exactly the original signed graph.
Its two coordinate functions are the original phase and its quadratic
unit, including when the graph is empty. -/
theorem selectedGraphFibre_labels (A : Phase k p n) (z : Vec (Alg k) p) {b : ℕ} (size : A.bounded b) (e : S →ₐ[k] Ω)
    (T : OpenClosedCut (Spec (.of (Poly S (n+2)))))
    (cut : T.pull (sp (MvPolynomial.map (σ:=Fin (n+2)) e.toRingHom)) =
      canonicalSupportCut Ω (graph (A.domain z) (A.value z) (A.unit z)) ((n+2)+1)) :
    OriginalSignedFibreLabel (coord S (a₀)) (coord S (a₁)) (T.pull (markedChartOpen S (a₁)))
      A z (f₀) (sp e.toRingHom) := by
  let graphSet := graph (A.domain z) (A.value z) (A.unit z)
  let fibreSize := A.geometricFibre_bounded size z
  have nonzero := unit_nonzero (A.geometricFibre z) fibreSize
  have complexityGraph : ∃ c, complexity graphSet c := ⟨_,complexity_nullary (A.geometricFibre z) fibreSize⟩
  let f := f₀
  let t := sp e.toRingHom
  let v := pullback.fst f t
  let s := pullback.snd f t
  let m := markedChartBaseChange (a₁) e.toRingHom
  let O := markedChartOpen Ω (a₁)
  let sq := markedChartBaseChange_isPullback (a₁) e.toRingHom
  let orig := IsPullback.of_hasPullback f t
  let E := orig.isoIsPullback _ _ sq
  have ev : E.hom ≫ sp m = v := orig.isoIsPullback_hom_fst _ _ sq
  have es : E.hom ≫ markedChartStructure Ω (a₁) = s := orig.isoIsPullback_hom_snd _ _ sq
  let g := E.hom ≫ O
  have mono : Mono g := by dsimp only [g,O]; infer_instance
  have gnd : g ≫ Spec.algebraMap Ω (Poly Ω (n+2)) = s := by simpa only [g,O,markedChartStructure,Category.assoc] using es
  have fibre : (T.pull (markedChartOpen S (a₁))).pull v =
      (canonicalSupportCut Ω graphSet ((n+2)+1)).pull g := by
    have top : sp m ≫ markedChartOpen S (a₁) = O ≫ sp (MvPolynomial.map (σ:=Fin (n+2)) e.toRingHom) :=
      (principalChartMap_isPullback (MvPolynomial.map (σ:=Fin (n+2)) e.toRingHom) (X (a₁)) (X (a₁))
        (MvPolynomial.map_X e.toRingHom (a₁))).w
    rw [← cut,OpenClosedCut.pull_comp,OpenClosedCut.pull_comp,← ev]
    exact congrArg T.pull (by simpa only [g,Category.assoc] using congrArg (E.hom ≫ ·) top)
  have nz (x : graphSet) : x.val (a₁) ≠ 0 := by
    have h := nonzero x.val x.property
    simpa only [coordinate,eval_X] using h
  let point (x : graphSet) := sp (unitPoint (a₁) x.val (nz x)).toRingHom ≫ E.inv
  have first (x : graphSet) : point x ≫ g = sp (eval x.val) := by
    simpa only [point,g,Category.assoc,Iso.inv_hom_id_assoc,O] using unitPoint_open (a₁) x.val (nz x)
  have image (w : Spec (.of Ω) ⟶ pullback f t) (x : Vec Ω (n+2)) (hw : w ≫ g = sp (eval x)) :
      w default ∈ ((T.pull (markedChartOpen S (a₁))).pull v).support ↔ x ∈ graphSet := by
    rw [fibre,OpenClosedCut.support_pull]
    rw [Set.mem_preimage]
    rw [← Scheme.Hom.comp_apply,hw,evalAtPoint,canonicalSupportCut_coordinate,
      supportLayerRemainder_exhausts graphSet complexityGraph]
    simp
  unfold OriginalSignedFibreLabel
  refine ⟨n+2,graphSet,fun x ↦ back (m:=n) x 0,fun x ↦ back (m:=n) x 1,.graph,g,fibre,point,?_,?_⟩
  · intro x
    let a := unitPoint (a₁) x.val (nz x)
    refine ⟨?_,first x,?_⟩
    · change point x ≫ s = 𝟙 _
      rw [←gnd,← Category.assoc,first,Spec.algebraMap,← Spec.map_comp,← Spec.map_id]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c ↦ eval_C ..))
    · let q := a.toRingHom.comp m
      have mapCoord (i : Fin (n+2)) : q (coord S i) = x.val i := by
        change a ((principalChartMap _ _ _ _) (coord S i))=_
        rw [principalChartMap_apply,map_X,unitPoint_val,eval_X]
      have scalar (c : k) : q (algebraMap k (chart S) c) = algebraMap k Ω c := by
        change a (principalChartMap _ _ _ _ (algebraMap (Poly S (n+2)) (chart S) (C (algebraMap k S c))))=_
        rw [principalChartMap_apply,map_C,unitPoint_val,eval_C]
        exact e.commutes c
      let b : (chart S) →ₐ[k] Ω := { q with commutes' := scalar }
      refine ⟨b,?_,mapCoord (a₀),mapCoord (a₁)⟩
      change point x ≫ v = sp b.toRingHom
      rw [← ev]
      simp only [point,Category.assoc,Iso.inv_hom_id_assoc]
      exact (Spec.map_comp _ _).symm
  · intro w sectionEq
    obtain ⟨x,hx⟩ := geometricSectionCoords g w (by rwa [Category.assoc,gnd])
    rw [image w x hx]
    exact ⟨fun h ↦ ⟨⟨x,h⟩,(cancel_mono g).mp (hx.trans (first ⟨x,h⟩).symm)⟩,
      fun ⟨y,hy⟩ ↦ (image w x hx).mp (hy ▸ (image (point y) y.val (first y)).mpr y.property)⟩
end Fibre
end DimensionGrowth.Fourier
