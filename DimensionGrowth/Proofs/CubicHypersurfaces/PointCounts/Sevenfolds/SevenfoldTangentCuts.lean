/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldPencilCuts
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.FlatTangentHyperplanes
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldPlaneFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCodimension
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! The flat witnesses and the pencils through contained six-spaces use
one list of proper hyperplane cuts. Outside them, an original point on a
short space still witnesses intersection with the final good locus. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- Simultaneous tangent alternatives at every smooth projective witness,
including witnesses outside the locus used for the space count. -/
theorem sevenfoldSmooth_tangentCuts :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (F : Poly k 9),
      F.IsHomogeneous 3 → Irreducible F → 4 ≤ effective F → dimAtMost (singularCone F) 6 →
      ∃ cuts : Finset (Module.Dual k (Vec k 9)), cuts.card ≤ D ∧ (∀ l ∈ cuts, l ≠ 0) ∧
        ∀ (p : Vec k 9) (O : Set (Vec k 9)), p ≠ 0 → eval p F = 0 → gradientAt F p ≠ 0 →
          (∀ l ∈ cuts, ∀ x ∈ O, l x ≠ 0) → sevenfoldTangentCases F p O := by
  obtain ⟨d₁,pencils⟩ := sevenfoldPencils_uniformCuts
  obtain ⟨d₂,flats⟩ := flatCubic_tangentHyperplanes 7
  refine ⟨d₁+d₂,?_⟩
  classical
  intro k _ _ _ F hom irr rank sing
  obtain ⟨A,hA,nA,pencil⟩ := pencils k F hom irr rank sing
  obtain ⟨B,hB,nB,flat⟩ := flats k F hom irr
  refine ⟨A ∪ B,(Finset.card_union_le A B).trans (Nat.add_le_add hA hB),
    fun l hl ↦ (Finset.mem_union.mp hl).elim (nA l) (nB l),?_⟩
  intro p O np onF smooth off
  by_cases contains : ∃ U ∈ cubicCodimTwoSpaces (d := 6) F, ∀ x ∈ U, dot x (gradientAt F p) = 0
  · exact pencil p O onF smooth contains fun l hl ↦ off l (Finset.mem_union_left B hl)
  by_cases nonflat : ∃ v, dot v (gradientAt F p) = 0 ∧ eval v (polar F p) ≠ 0
  · refine Or.inr (Or.inl ⟨nonflat,fun U hU ↦ ?_⟩)
    by_contra! all
    exact contains ⟨U,hU,all⟩
  obtain ⟨l,hl,tangent⟩ := flat p np onF smooth fun v hv ↦ by_contra fun ne ↦ nonflat ⟨v,hv,ne⟩
  exact Or.inl fun x hx tx ↦ off l (Finset.mem_union_right A hl) x hx ((tangent x).mp tx)

/-- Intersect each chart with the same list of linear inequations. -/
theorem complexity_offHyperplanes {k : Type} [Field k] {n b D : ℕ} {O : Set (Vec k n)}
    (comp : complexity O b) (cuts : Finset (Module.Dual k (Vec k n))) (size : cuts.card ≤ D) :
    complexity {x ∈ O | ∀ l ∈ cuts, l x ≠ 0} (b+(D+1)) := by
  let V : Chart k n := ⟨[],cuts.toList.map functionalPolynomial⟩
  have bounded : V.bounded (D+1) := by
    refine ⟨by simpa [V] using size.trans (Nat.le_succ D),?_⟩
    intro P hP
    obtain ⟨l,_,rfl⟩ : ∃ l ∈ cuts, functionalPolynomial l = P := by simpa [V] using hP
    exact (functionalPolynomial_hom l).totalDegree_le.trans (by omega)
  have mem (x) : x ∈ V.carrier ↔ ∀ l ∈ cuts, l x ≠ 0 := by simp [V,Chart.carrier,eval_functionalPolynomial]
  obtain ⟨hn,parts,len,charts,cover⟩ := comp
  refine ⟨by omega,parts.map (·.meet V),by simpa using len.trans (Nat.le_add_right ..),?_,?_⟩
  · intro W hW
    obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hW
    exact Chart.bounded_meet (charts U hU) bounded
  · ext x
    simp only [cover,Set.mem_ofPred_eq,List.mem_map,← mem x]
    constructor
    · rintro ⟨⟨U,hU,hx⟩,hv⟩
      exact ⟨_,⟨U,hU,rfl⟩,(Chart.meet_mem ..).mpr ⟨hx,hv⟩⟩
    · rintro ⟨_,⟨U,hU,rfl⟩,hx⟩
      obtain ⟨hu,hv⟩ := (Chart.meet_mem ..).mp hx
      exact ⟨⟨U,hU,hu⟩,hv⟩

/-- At original projective height B, a bounded list of geometric hyperplanes
on an integral cubic sevenfold costs O_K(B⁷), uniformly in all coefficients. -/
theorem sevenfoldHyperplaneSections_height (K : Type) [Field K] [NumberField K] (D : ℕ) :
    ∃ C > (0:ℝ), ∀ (F : Poly K 9) (cuts : Finset (Module.Dual (Alg K) (Vec (Alg K) 9))),
      geoForm 3 F → cuts.card ≤ D → (∀ l ∈ cuts, l ≠ 0) → ∀ B ≥ (1:ℝ),
        CardBound {p ∈ atHeight (hypersurface F) B | ∃ l ∈ cuts, l (extendVec (algebraMap K (Alg K)) p.rep) = 0}
          (C*B^7) := by
  classical
  obtain ⟨c,hc,bound⟩ := properCubicSection_height_count K 6 1
  refine ⟨((D:ℝ)+1)*c,by positivity,?_⟩
  intro F cuts geo size nz B hB
  let x (p : Point K 9) := extendVec (algebraMap K (Alg K)) p.rep
  let pts (l : cuts) := atHeight {p : Point K 9 | eval (x p) (geometric F) = 0 ∧ eval (x p) (functionalPolynomial l.val) = 0} B
  have each (l : cuts) : CardBound (pts l) (c*B^7) := by
    have nonzero : functionalPolynomial l.val ≠ 0 := fun h ↦ nz _ l.property (LinearMap.ext fun v ↦
      (eval_functionalPolynomial _ v).symm.trans (by rw [h,map_zero,LinearMap.zero_apply]))
    have proper : ¬ geometric F ∣ functionalPolynomial l.val := by
      intro dv
      have deg := totalDegree_le_of_dvd_of_isDomain dv nonzero
      have hom : (geometric F).IsHomogeneous 3 := geo.1.map _
      rw [hom.totalDegree geo.2.ne_zero,(functionalPolynomial_hom _).totalDegree nonzero] at deg
      omega
    exact bound _ _ 1 (geo.1.map _) geo.2 (functionalPolynomial_hom _) (by decide) le_rfl proper B hB
  refine (cardBound_of_finite_cover _ pts ?_ each).weaken ?_
  · rintro p ⟨⟨onF,height⟩,l,hl,hit⟩
    exact ⟨⟨l,hl⟩,⟨(MvPolynomial.map_eval _ p.rep F).symm.trans
      ((show eval p.rep F = 0 from onF) ▸ map_zero _),(eval_functionalPolynomial l _).trans hit⟩,height⟩
  · rw [mul_assoc,Fintype.card_coe]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr size).trans (by linarith)) (by positivity)

/-- The remaining flag estimate asks for the original counted point to belong
to the good locus and to some short contained rational three-space. The
point itself then survives every further cut not passing through it. -/
def sevenfoldShortFlagGeometry (K : Type) [Field K] [NumberField K] (ε L : ℝ) : Prop :=
  ∃ (b : ℕ) (M A c : ℝ), 0 < M ∧ 1 ≤ A ∧ 0 < c ∧ ∀ (F : Poly K 9) (B : ℝ),
    geoForm 3 F → 2 ≤ B → ¬singularCodim F 1 → 8 ≤ effective F → shortFree F (M*B) →
    (6 ≤ affineDim (gaussCone (geometric F)) ∨ affineDim (singularCone (geometric F)) ≤ 4) →
    let R := A*B^(5/8:ℝ)
    ∃ O : Set (Vec (Alg K) 9), complexity O b ∧ sevenfoldAvoidsFiveSpaces (geometric F) O ∧
      CardBound {q ∈ sevenfoldSmoothResidual F B R L | ¬ (extendVec (algebraMap K (Alg K)) q.rep ∈ O ∧
        ∃ W : Submodule K (Vec K 9), finrank K W = 4 ∧ (∀ y ∈ W, eval y F = 0) ∧ q.rep ∈ W ∧ planeHeight W ≤ R)}
        (c*B^(7+ε))

theorem sevenfoldOpenTangentGeometry_of_flags (K : Type) [Field K] [NumberField K] {ε L : ℝ}
    (hε : 0 < ε) (flags : sevenfoldShortFlagGeometry K ε L) : sevenfoldOpenTangentGeometry K ε L := by
  obtain ⟨b,M,A,c,hM,hA,hc,choose⟩ := flags
  obtain ⟨D,allCuts⟩ := sevenfoldSmooth_tangentCuts
  obtain ⟨a,ha,cost⟩ := sevenfoldHyperplaneSections_height K D
  refine ⟨b+(D+1),M,A,c+a,hM,hA,add_pos hc ha,?_⟩
  intro F B geo hB normal rank free scope
  obtain ⟨O,comp,avoid,uncovered⟩ := choose F B geo hB normal rank free scope
  obtain ⟨s,hs,sc⟩ := cubic_singularCodim_exists geo
  have ne : s ≠ 1 := fun eq ↦ normal (eq ▸ sc)
  obtain ⟨e,de,rel⟩ := sc
  have dim : dimAtMost (singularCone (geometric F)) 6 := Or.inr ⟨e,de,by omega⟩
  have eff : 4 ≤ effective (geometric F) := by rw [geometric,effective_baseChange]; omega
  obtain ⟨cuts,size,nz,cases⟩ := allCuts (Alg K) _ (geo.1.map _) geo.2 eff dim
  let O' := {x ∈ O | ∀ l ∈ cuts, l x ≠ 0}
  let ι := algebraMap K (Alg K)
  refine ⟨O',complexity_offHyperplanes comp cuts size,⟨fun U rk van x hx ↦ avoid U rk van x hx.1,?_⟩,?_⟩
  · intro p onF smooth
    obtain ⟨np,van,regular⟩ := geometric_smoothRepresentative onF smooth
    exact cases _ O' np van regular fun l hl x hx ↦ hx.2 l hl
  have unit : 1 ≤ B := by linarith
  have paid := (cost F cuts geo size nz B unit).weaken (show a*B^7 ≤ a*B^(7+ε) by
    apply mul_le_mul_of_nonneg_left _ ha.le
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le unit (by norm_num; linarith))
  rw [add_mul]
  apply (uncovered.union paid).subset
  rintro q ⟨res,missing⟩
  by_cases hit : ∃ l ∈ cuts, l (extendVec ι q.rep) = 0
  · exact Or.inr ⟨res.1,hit⟩
  apply Or.inl
  refine ⟨res,?_⟩
  rintro ⟨inO,W,rk,van,onW,short⟩
  exact missing ⟨W,⟨rk,van,extendVec ι q.rep,⟨inO,fun l hl eq ↦ hit ⟨l,hl,eq⟩⟩,
    Submodule.subset_span ⟨_,onW,rfl⟩⟩,onW,short⟩

end DimensionGrowth
