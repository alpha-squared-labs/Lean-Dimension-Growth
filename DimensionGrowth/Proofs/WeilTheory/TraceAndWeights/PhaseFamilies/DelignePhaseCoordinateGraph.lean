/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneCompactFibreRealization
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPolynomialSource
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneChartExtensionSum
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarKernelPairs
import all DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.PolynomialPhaseBounds

/-! The simultaneous graph makes both functions coordinate polynomials even
when they have no polynomial representatives on the original closure. The
finite-field sum and the geometric ranks are compared degree by degree. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] {m n : ℕ} (A : Phase k m n)

def phaseCoordinateGraph : Phase k m (n+2) where
  domain t := graph (A.domain t) (A.value t) (A.unit t)
  value _ y := back (m := n) y 0
  unit _ y := back (m := n) y 1

theorem phaseCoordinateGraph_definedOver (desc : A.definedOver) : (phaseCoordinateGraph A).definedOver := by
  intro σ t y
  have d := desc σ t (front (n := 2) y)
  refine ⟨?_,fun _ ↦ ⟨rfl,rfl⟩⟩
  constructor
  · rintro ⟨mem,eq⟩
    obtain ⟨a,b⟩ := d.2 (d.1.mp mem)
    refine ⟨d.1.mp mem,?_⟩
    funext i
    apply σ.injective
    fin_cases i
    · exact (congrFun eq 0).trans a
    · exact (congrFun eq 1).trans b
  · rintro ⟨mem,eq⟩
    obtain ⟨a,b⟩ := d.2 mem
    refine ⟨d.1.mpr mem,?_⟩
    funext i
    fin_cases i
    · exact (congrArg σ (congrFun eq 0)).trans a.symm
    · exact (congrArg σ (congrFun eq 1)).trans b.symm

theorem phaseCoordinateGraph_sum [Fintype k] (desc : A.definedOver) {E : Type} [Field E] [Fintype E]
    [Algebra k E] [FiniteDimensional k E] (j : E →ₐ[k] Alg k) (z : Vec E m) (ψ : AddChar k ℂ) :
    extensionSum A j ψ z = extensionSum (phaseCoordinateGraph A) j ψ z := by
  let t := extendVec j.toRingHom z
  let B := phaseCoordinateGraph A
  let e : (Σ _ : Unit, ↥(B.domain t)) ≃ ↥(A.domain t) :=
    { toFun := fun y ↦ ⟨front y.2.val,y.2.property.1⟩
      invFun := fun x ↦ ⟨(),⟨BettiPhaseGraph.sectionPoint (A.value t) (A.unit t) x.val,section_mem _ _ _ _ x.property⟩⟩
      left_inv := fun ⟨(),y⟩ ↦ congrArg (Sigma.mk ()) (Subtype.ext (section_front _ _ _ y.property))
      right_inv := fun x ↦ Subtype.ext (front_section _ _ _) }
  have h := extensionSum_eq_chartFamily j z A desc (fun _ : Unit ↦ B)
    (fun _ ↦ phaseCoordinateGraph_definedOver A desc) ψ e (fun _ ↦ Fin.castAdd 2) (fun _ _ _ ↦ rfl)
    (fun _ y ↦ ⟨congrFun y.property.2 0,congrFun y.property.2 1⟩)
  simpa [B] using h

/-- The graph family is bounded in the original joint parameter and space
coordinates. Both new functions are coordinate projections. -/
theorem phaseCoordinateGraph_bounded {b : ℕ} (size : A.bounded b) :
    ∃ B, (phaseCoordinateGraph A).bounded B := by
  let N := m+(n+2)
  let B := phaseCoordinateGraph A
  let pick (j : Fin 2) : Fin ((m+n)+1) → Fin N :=
    Fin.append (Fin.append (Fin.castAdd (n+2)) (fun a : Fin n ↦ (a.castAdd 2).natAdd m))
      (fun _ ↦ (j.natAdd n).natAdd m)
  let read (v : Vec (Alg k) m → Vec (Alg k) n → Alg k) (y : Vec (Alg k) (m+n)) := v (front y) (back y)
  let mask (v) (j : Fin 2) := {y : Vec (Alg k) N | y ∘ pick j ∈ functionGraph (joint A.domain) (read v)}
  have test (v) (j : Fin 2) (y : Vec (Alg k) N) :
      y ∈ mask v j ↔ front (back (m := m) y) ∈ A.domain (front y) ∧
        back (m := n) (back (m := m) y) j = v (front y) (front (back (m := m) y)) := by
    let x := front (n := 1) (y ∘ pick j)
    have par : front (n := n) x = front (n := n+2) y := by
      funext i
      exact congrArg y ((Fin.append_left _ _ (i.castAdd n)).trans (Fin.append_left _ _ i))
    have source : back (m := m) x = front (n := 2) (back (m := m) y) := by
      funext i
      exact congrArg y ((Fin.append_left _ _ (i.natAdd m)).trans (Fin.append_right _ _ i))
    have last : (y ∘ pick j) (Fin.last (m+n)) = back (m := n) (back (m := m) y) j := by
      change y (pick j ((0 : Fin 1).natAdd (m+n))) = _
      simp [pick,back,Fin.append_right]
    change (back x ∈ A.domain (front x) ∧ _ = v (front x) (back x)) ↔ _
    rw [par,source,last]
  have eq : mask A.value 0 ∩ mask A.unit 1 = joint B.domain := by
    ext y
    rw [Set.mem_inter_iff,test,test]
    constructor
    · rintro ⟨⟨mem,val⟩,_,unit⟩
      exact ⟨mem,by funext j; fin_cases j <;> assumption⟩
    · rintro ⟨mem,coords⟩
      exact ⟨⟨mem,congrFun coords 0⟩,mem,congrFun coords 1⟩
  have cx : complexity (mask A.value 0 ∩ mask A.unit 1) _ :=
    complexity.inter (complexity.pullCoordinates size.2.1 (pick 0))
      (complexity.pullCoordinates size.2.2.1 (pick 1))
  rw [eq] at cx
  obtain ⟨D,hD⟩ := polynomialGraph_complexity N ((N+b)+(N+b)+(N+b)*(N+b)) 1
  let coord (i : Fin 2) : Poly (Alg k) N := X ((i.natAdd n).natAdd m)
  have readCoord (i : Fin 2) : (fun x : Vec (Alg k) N ↦ back (m := n) (back (m := m) x) i) =
      fun x ↦ eval x (coord i) := by simp [coord,back]
  refine ⟨max _ D,cx.enlarge (le_max_left ..),?_,?_,?_,?_,?_⟩
  · change complexity (functionGraph _ (fun x ↦ back (m := n) (back (m := m) x) 0)) _
    rw [readCoord]
    exact (hD _ _ _ cx (by simp [coord])).enlarge (le_max_right ..)
  · change complexity (functionGraph _ (fun x ↦ back (m := n) (back (m := m) x) 1)) _
    rw [readCoord]
    exact (hD _ _ _ cx (by simp [coord])).enlarge (le_max_right ..)
  · change regOn _ (fun x ↦ back (m := n) (back (m := m) x) 0)
    rw [readCoord]
    exact polynomialRegOn _ _
  · change regOn _ (fun x ↦ back (m := n) (back (m := m) x) 1)
    rw [readCoord]
    exact polynomialRegOn _ _
  · intro y hy
    have unit := congrFun hy.2 (1 : Fin 2)
    have good (z : Vec (Alg k) m) (x : Vec (Alg k) n) (mem : x ∈ A.domain z) : A.unit z x ≠ 0 := by
      have e := size.2.2.2.2.2 (Fin.append z x)
      simpa [joint,front,back] using e (by simpa [joint,front,back] using mem)
    exact fun h ↦ good _ _ hy.1 (unit.symm.trans h)

theorem phaseCoordinateGraph_rank [Fintype k] (seed : EtaleData) (ι : Coeff →+* ℂ)
    (t : Vec (Alg k) m) {b : ℕ} (size : A.bounded b) (odd : ringChar k ≠ 2)
    (pt : (A.domain t).Nonempty)
    (missing : ¬ ∃ P Q, represents P (A.domain t) (A.value t) ∧ represents Q (A.domain t) (A.unit t))
    (ψ : AddChar k ℂ) (i : ℕ) :
    ((seed.withBettiGraphRanks ι).withGeometricRanks ι).rank A ψ t i =
      ((seed.withBettiGraphRanks ι).withGeometricRanks ι).rank (phaseCoordinateGraph A) ψ t i := by
  let S := graph (A.domain t) (A.value t) (A.unit t)
  let B := A.geometricFibre t
  have bs := A.geometricFibre_bounded size t
  have cx : ∃ c, complexity S c := ⟨_,complexity_nullary B bs⟩
  have nz := unit_nonzero B bs
  have f (y : Vec (Alg k) (n+2)) (a : Fin 2) : eval y (coordinate a) = back (m := n) y a := by simp [coordinate,back]
  have r := ranks_of_representatives (seed.withBettiGraphRanks ι) ι (phaseCoordinateGraph A) t
    (coordinate 0) (coordinate 1) (fun y _ ↦ f y 0) (fun y _ ↦ f y 1) cx nz odd ψ i
  exact (ranks_without_representatives seed ι B bs odd ψ i pt missing).trans r.symm


/-- Graph coordinates preserve the residue-field roots. Cohomological
amplitude on the original fibre truncates the graph trace at twice the
original ambient dimension. -/
theorem compactFibreSpectrum_of_coordinateGraph [Fintype k] (seed : EtaleData) (ι : Coeff →+* ℂ)
    (t : Vec (Alg k) m) (desc : A.definedOver) {b : ℕ} (size : A.bounded b) (odd : ringChar k ≠ 2)
    (pt : (A.domain t).Nonempty)
    (missing : ¬ ∃ P Q, represents P (A.domain t) (A.value t) ∧ represents Q (A.domain t) (A.unit t))
    (ψ : AddChar k ℂ) (G : CompactFibreSpectrum seed ι (phaseCoordinateGraph A) ψ t) :
    Nonempty (CompactFibreSpectrum seed ι A ψ t) := by
  have count (i : ℕ) := (G.card i).trans (phaseCoordinateGraph_rank A seed ι t size odd pt missing ψ i).symm
  refine ⟨⟨G.roots,count,G.weight,?_⟩⟩
  intro E _ _ _ j z eq
  rw [phaseCoordinateGraph_sum A desc j z ψ,G.trace E j z eq]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro i _ hi
  have zero := geometricGraphRanks_above_dimension seed ι A size t odd ψ
    ((affineDim_mono (Set.subset_univ (A.domain t))).trans_eq (affineDim_univ n))
    (show 2*n < i by rw [Finset.mem_range] at hi; omega)
  simp [Multiset.card_eq_zero.mp ((count i).trans zero)]

end DimensionGrowth.Deligne
