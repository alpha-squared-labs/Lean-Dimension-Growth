/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioPrincipalMarkedGraph
public import DimensionGrowth.Proofs.Fourier.CubicRatio.DeterminantCharts.RatioDeterminantUniformGraph

/-! The original canonical selector of the fractional graph is the
closed-graph selector on the marked chart after scalar extension. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Topology
namespace DimensionGrowth.RatioLeray
open BettiIncidenceBaseChange BettiPhaseGraph EndpointOrthogonality Deligne CurveMarkedIdeal DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000
variable {K S : Type} [Field K] [IsAlgClosed K] [CommRing S] {n : ℕ}
    (D N : Poly K n) (α : K →+* S)
local notation "w" => (1 : Fin 2).natAdd n
local notation "z" => (0 : Fin 2).natAdd n
local notation "j" => rename (Fin.castAdd 2 : Fin n → Fin (n+2))
local notation "sp" a:arg => Spec.map (CommRingCat.ofHom (a))
local notation "d" => MvPolynomial.map α D
local notation "num" => MvPolynomial.map α N
local notation "ev" => principalGraphEval D N
local notation "g" => componentSelectorFibreMap (n+2) α
local notation "o" => markedChartOpen S (w)
local notation "c" => principalMarkedGraphMap (d) (num)
local notation "W" => Set.range (PrimeSpectrum.comap (ev).toRingHom)
local notation "T" A:arg f:arg u:arg depth:arg => canonicalSupportCut K (graph (A) (f) (u)) (depth)

omit [IsAlgClosed K] in
private theorem graphLocus_constructible : IsConstructible (W) := by
  let V := PrimeSpectrum.basicOpen ((j) D)
  let C := PrimeSpectrum.zeroLocus ({X (w) - (j) D,(j) D * X (z) - (j) N} : Set (Poly K (n+2)))
  have eq : (W) = (V : Set (PrimeSpectrum _)) ∩ C := by
    ext p
    rw [principalGraphEval_range]
    change _ ↔ _ ∧ _ ∈ PrimeSpectrum.zeroLocus _
    rw [PrimeSpectrum.mem_zeroLocus,Set.insert_subset_iff,Set.singleton_subset_iff]
    rfl
  rw [eq]
  exact (TopologicalSpace.NoetherianSpace.isCompact _ |>.isConstructible V.isOpen).inter
    ((TopologicalSpace.NoetherianSpace.isCompact _ |>.isConstructible (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl).of_compl)

private theorem graphLocus_canonical (A : Set (Vec K n)) (f u : Vec K n → K)
    (dom : ∀ x, x ∈ A ↔ eval x D ≠ 0) (val : ∀ x ∈ A, eval x D * f x = eval x N)
    (unit : ∀ x ∈ A, u x = eval x D) (m : ℕ) :
    T A f u m = schemeSupportCut (X:=Spec (.of (Poly K (n+2)))) (W) m := by
  apply canonicalSupportCut_eq_scheme _ _ (graphLocus_constructible D N)
  intro x
  rw [principalGraphEval_range]
  let y := front (n:=2) x
  have read (P : Poly K n) : eval x ((j) P) = eval y P := eval_rename ..
  change (eval x ((j) D) ≠ 0 ∧ eval x (X (w) - (j) D) = 0 ∧
    eval x ((j) D * X (z) - (j) N) = 0) ↔ y ∈ A ∧ back x = ![f y,u y]
  rw [map_sub,map_sub,map_mul,eval_X,eval_X,read,read,sub_eq_zero,sub_eq_zero]
  constructor
  · rintro ⟨h,h₁,h₀⟩
    have mem := (dom y).mpr h
    refine ⟨mem,funext fun i ↦ ?_⟩
    fin_cases i
    · exact mul_left_cancel₀ h (h₀.trans (val y mem).symm)
    · exact h₁.trans (unit y mem).symm
  · rintro ⟨mem,h⟩
    exact ⟨(dom y).mp mem,(congrFun h 1).trans (unit y mem),by
      rw [show x (z) = f y from congrFun h 0]; exact val y mem⟩

/-- All primes of the pulled-back graph are those of the original
determinant localization. The equality holds for the complete selector at
each depth, before choosing coefficients or a compactification. -/
theorem principalMarkedGraph_cut (A : Set (Vec K n)) (f u : Vec K n → K)
    (dom : ∀ x, x ∈ A ↔ eval x D ≠ 0) (val : ∀ x ∈ A, eval x D * f x = eval x N)
    (unit : ∀ x ∈ A, u x = eval x D) (m : ℕ) :
    (((T A f u m).pull (g)).pull (o)) = schemeSupportCut (Set.range (sp (c).toRingHom).base) m := by
  let h := markedChartOpen S (w) ≫ (g)
  let base := sp α
  have sq := (isPullback_SpecMap_of_isPushout _ _ _ _
    (Stacks.AlgebraicGeometry.ProjBaseChange.isPushout_mvPolynomial_map α (Fin (n+2)))).flip
  have : UniversallyOpen (g) := MorphismProperty.of_isPullback (P:=@UniversallyOpen) sq.flip
    (inferInstanceAs (UniversallyOpen base))
  have op : IsOpenMap h := (g).isOpenMap.comp (o).isOpenEmbedding.isOpenMap
  rw [OpenClosedCut.pull_comp,graphLocus_canonical D N A f u dom val unit,schemeSupportCut_pull h op]
  congr 1
  have fac : sp (c).toRingHom ≫ (o) = sp (principalGraphEval (d) (num)).toRingHom := by
    rw [markedChartOpen,Spec.algebraMap,←Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (principalMarkedGraphMap_apply (d) (num))))
  ext p
  have back (P : Poly K n) : MvPolynomial.map α ((j) P) = (j) (MvPolynomial.map α P) := map_rename ..
  have test : h p ∈ (W) ↔ (o) p ∈ Set.range (PrimeSpectrum.comap (principalGraphEval (d) (num)).toRingHom) := by
    rw [principalGraphEval_range,principalGraphEval_range]
    change (MvPolynomial.map α ((j) D) ∉ ((o) p).asIdeal ∧ MvPolynomial.map α (X (w) - (j) D) ∈ ((o) p).asIdeal ∧
      MvPolynomial.map α ((j) D * X (z) - (j) N) ∈ ((o) p).asIdeal) ↔ _
    simp only [map_sub,map_mul,map_X,back]
  refine test.trans ⟨?_,?_⟩
  · rintro ⟨q,e⟩
    refine ⟨q,(o).isOpenEmbedding.injective ?_⟩
    change ((sp (c).toRingHom ≫ (o)) q) = (o) p
    rwa [fac]
  · rintro ⟨q,rfl⟩
    exact ⟨q,(congrArg (fun v : Spec (.of (Localization.Away (d))) ⟶ Spec (.of (Poly S (n+2))) ↦ v q) fac).symm⟩

end DimensionGrowth.RatioLeray
