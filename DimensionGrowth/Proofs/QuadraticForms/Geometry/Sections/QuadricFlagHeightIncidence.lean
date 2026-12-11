/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.IncidenceHeights
import Mathlib.NumberTheory.Height.MvPolynomial

/-! One integer incidence for each pivot and pair of rank minors.
The auxiliaries are arbitrary geometric frame entries and the entries
of the quadratic form; the only arithmetic outputs are normal coordinates. -/

@[expose] public noncomputable section
open scoped Classical
open Module Matrix MvPolynomial Height
namespace DimensionGrowth

def flagCubicExponents (n : ℕ) : Finset (Fin n →₀ ℕ) := (Finsupp.finite_of_degree_le 3).toFinset
abbrev FlagParameters (n : ℕ) := Fintype.card (flagCubicExponents n)

def flagCubicModel {R : Type} [CommRing R] {n : ℕ} (t : Vec R (FlagParameters n)) : Poly R n :=
  ∑ d : flagCubicExponents n, monomial d.val (t (Fintype.equivFin _ d))

theorem flagCubicModel_map {R L : Type} [CommRing R] [CommRing L] {n : ℕ}
    (φ : R →+* L) (t : Vec R (FlagParameters n)) :
    MvPolynomial.map φ (flagCubicModel t) = flagCubicModel (n:=n) (φ ∘ t) := by
  simp [flagCubicModel,map_monomial]

/-- Normalize a nonzero coefficient to one before using affine elimination.
The affine input tuple has height at most the original projective height. -/
theorem flagCubicModel_normalized {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly K n) (hom : F.IsHomogeneous 3) (nz : F ≠ 0) :
    ∃ (a : Kˣ) (t : Vec K (FlagParameters n)), flagCubicModel t = (a : K) • F ∧
      mulHeight (Fin.snoc t 1) ≤ coeffHeight F := by
  let D := flagCubicExponents n
  have covered : F.support ⊆ D := by
    intro d hd
    simpa only [D,flagCubicExponents,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,Finsupp.degree_eq_sum,
      Finsupp.sum_fintype d (fun _ a ↦ a) (fun _ ↦ rfl)] using (le_totalDegree hd).trans hom.totalDegree_le
  obtain ⟨d,mem⟩ := Finset.ne_empty_iff_nonempty.mp (fun empty ↦ nz (support_eq_empty.mp empty))
  let a := (Units.mk0 (F.coeff d) (mem_support_iff.mp mem))⁻¹
  let v (i : D) := F.coeff i.val
  let e := Fintype.equivFin D
  let t := (a:K) • (v ∘ e.symm)
  have recover : ∑ i : D, monomial i.val (v i) = F := by
    rw [show ∑ i : D, monomial i.val (v i) = ∑ i ∈ D, monomial i (F.coeff i) from
      Finset.sum_coe_sort D (fun i ↦ monomial i (F.coeff i))]
    exact ((F.as_sum).trans (Finset.sum_subset covered fun i _ out ↦ by simp [notMem_support_iff.mp out])).symm
  have scale : flagCubicModel t = (a:K) • F := by
    rw [← recover,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change monomial i.val ((a:K) * v (e.symm (e i))) = _
    simp [smul_monomial]
  let j := e ⟨d,covered mem⟩
  have pivot : t j = 1 := by simp [t,j,e,v,a,mem_support_iff.mp mem]
  have fixed : Fin.snoc t (1:K) = t ∘ Fin.snoc id j := by
    funext i
    cases i using Fin.lastCases <;> simp [pivot]
  refine ⟨a,t,scale,?_⟩
  rw [fixed]
  have ht : mulHeight t = coeffHeight F := by
    rw [show t = _ from rfl,mulHeight_smul_eq_mulHeight _ a.ne_zero,mulHeight_comp_equiv]
    exact (Finsupp.mulHeight_eq_of_support_subset F.coeff D covered).symm
  exact (mulHeight_comp_le _ _).trans_eq ht

abbrev FlagFrameSlot (n s : ℕ) := Fin n ⊕ ((Fin n × Fin s) ⊕ (Fin n × Fin n))
abbrev FlagFrameLength (n s : ℕ) := Fintype.card (FlagFrameSlot n s)

def flagFrameSlot {n s : ℕ} := Fintype.equivFin (FlagFrameSlot n s)
def flagNormalEntries {R : Type} {n s : ℕ} (z : Vec R (FlagFrameLength n s)) : Vec R n :=
  fun j ↦ z (flagFrameSlot (.inl j))
def flagBasisEntries {R : Type} {n s : ℕ} (z : Vec R (FlagFrameLength n s)) : Matrix (Fin n) (Fin s) R :=
  Matrix.of fun i j ↦ z (flagFrameSlot (.inr (.inl (i,j))))
def flagQuadricEntries {R : Type} {n s : ℕ} (z : Vec R (FlagFrameLength n s)) : Mat R n :=
  Matrix.of fun i j ↦ z (flagFrameSlot (.inr (.inr (i,j))))

def flagFrameTuple {R : Type} {n s : ℕ} (y : Vec R n) (M : Matrix (Fin n) (Fin s) R)
    (Q : Mat R n) : Vec R (FlagFrameLength n s) :=
  Sum.elim y (Sum.elim (Function.uncurry M) (Function.uncurry Q)) ∘ flagFrameSlot.symm

theorem flagFrameTuple_read {R : Type} {n s : ℕ} (y : Vec R n) (M : Matrix (Fin n) (Fin s) R) (Q : Mat R n) :
    flagNormalEntries (flagFrameTuple y M Q) = y ∧ flagBasisEntries (flagFrameTuple y M Q) = M ∧
      flagQuadricEntries (flagFrameTuple y M Q) = Q := by
  refine ⟨funext fun i ↦ ?_,Matrix.ext fun i j ↦ ?_,Matrix.ext fun i j ↦ ?_⟩ <;>
    simp [flagFrameTuple,flagNormalEntries,flagBasisEntries,flagQuadricEntries,Function.uncurry]

abbrev FlagTestIndex (n s : ℕ) := Unit ⊕ ((Fin n × Fin n) ⊕ (Fin s ⊕ ((Fin s → Fin 3) × Fin n)))

def flagTestValue {R : Type} [CommRing R] {n s : ℕ} (F : Poly R n) (z : Vec R (FlagFrameLength n s))
    (j : Fin n) : FlagTestIndex n s → R :=
  let y := flagNormalEntries z
  let M := flagBasisEntries z
  let Q := flagQuadricEntries z
  Sum.elim (fun _ ↦ y j-1) (Sum.elim (fun ⟨i,l⟩ ↦ Q i l-Q l i) (Sum.elim (fun t ↦ y ⬝ᵥ M.col t)
    (fun ⟨g,i⟩ ↦ let x := M *ᵥ (fun h ↦ ((g h).val : R))
      eval x (pderiv i F) - (x ⬝ᵥ Q *ᵥ x) * y i)))

theorem flagTestValue_iff {k : Type} [Field k] {n s : ℕ} (F : Poly k n)
    (z : Vec k (FlagFrameLength n s)) (j : Fin n) :
    (∀ t, flagTestValue F z j t=0) ↔
      flagFrameTests F (flagBasisEntries z) (flagQuadricEntries z) (flagNormalEntries z) j := by
  simp only [flagTestValue,Sum.forall,forall_const,Sum.elim_inl,Sum.elim_inr,Prod.forall,sub_eq_zero]
  constructor
  · rintro ⟨unit,sym,orth,grid⟩
    exact ⟨unit,Matrix.IsSymm.ext (fun i j ↦ sym j i),orth,grid⟩
  · rintro ⟨unit,sym,orth,grid⟩
    exact ⟨unit,fun i j ↦ sym.apply j i,orth,grid⟩

theorem flagTestValue_map {R L : Type} [CommRing R] [CommRing L] {n s : ℕ} (φ : R →+* L)
    (F : Poly R n) (z : Vec R (FlagFrameLength n s)) (j : Fin n) (t : FlagTestIndex n s) :
    φ (flagTestValue F z j t) = flagTestValue (MvPolynomial.map φ F) (φ ∘ z) j t := by
  rcases t with _ | (⟨i,l⟩ | (h | ⟨g,i⟩))
  · simp [flagTestValue,flagNormalEntries]
  · simp [flagTestValue,flagQuadricEntries]
  · simp [flagTestValue,flagNormalEntries,flagBasisEntries,dotProduct]
  · let x := flagBasisEntries z *ᵥ (fun h ↦ ((g h).val : R))
    have xmap : φ ∘ x = flagBasisEntries (φ ∘ z) *ᵥ (fun h ↦ ((g h).val : L)) := by
      funext a
      simp [x,flagBasisEntries,Matrix.mulVec,dotProduct]
    change φ (eval x (pderiv i F) - (x ⬝ᵥ flagQuadricEntries z *ᵥ x) * flagNormalEntries z i) = _
    rw [map_sub,map_mul,MvPolynomial.map_eval,← pderiv_map,φ.map_dotProduct,
      show φ ∘ (flagQuadricEntries z *ᵥ x) = flagQuadricEntries (φ ∘ z) *ᵥ (φ ∘ x) from
        funext (φ.map_mulVec _ _),xmap]
    rfl

/-- The pivot of the normal, a full frame minor and a third-order
minor of the restricted quadratic form. All chart choices are finite. -/
abbrev FlagRankChart (n s : ℕ) :=
  Fin n × ((Fin s ↪ Fin n) × (Fin s ↪ Fin s)) × ((Fin 3 ↪ Fin s) × (Fin 3 ↪ Fin s))

def flagRankValue {R : Type} [CommRing R] {n s : ℕ} (c : FlagRankChart n s)
    (z : Vec R (FlagFrameLength n s)) : R :=
  let M := flagBasisEntries z
  let Q := flagQuadricEntries z
  (M.submatrix c.2.1.1 c.2.1.2).det * ((Mᵀ * Q * M).submatrix c.2.2.1 c.2.2.2).det

theorem flagRankValue_map {R L : Type} [CommRing R] [CommRing L] {n s : ℕ}
    (φ : R →+* L) (c : FlagRankChart n s) (z : Vec R (FlagFrameLength n s)) :
    φ (flagRankValue c z) = flagRankValue c (φ ∘ z) := by
  simp only [flagRankValue,map_mul,RingHom.map_det_submatrix,Matrix.map_mul]
  rfl

abbrev FlagChartRing (n s : ℕ) := Poly ℤ (FlagParameters n + FlagFrameLength n s)

def flagParameterVariables (n s : ℕ) : Vec (FlagChartRing n s) (FlagParameters n) :=
  X ∘ Fin.castAdd (FlagFrameLength n s)
def flagWitnessVariables (n s : ℕ) : Vec (FlagChartRing n s) (FlagFrameLength n s) :=
  X ∘ Fin.natAdd (FlagParameters n)

def flagChartEquations {n s : ℕ} (c : FlagRankChart n s) : List (FlagChartRing n s) :=
  Finset.univ.toList.map (flagTestValue (flagCubicModel (flagParameterVariables n s)) (flagWitnessVariables n s) c.1)
def flagChartOpen {n s : ℕ} (c : FlagRankChart n s) : List (FlagChartRing n s) :=
  [flagRankValue c (flagWitnessVariables n s)]

/-- Integer equations and a single open determinant condition cut out
exactly the normalized frame witnesses, over every field. -/
theorem flagChart_mem_iff {k : Type} [Field k] {n s : ℕ} (c : FlagRankChart n s)
    (t : Vec k (FlagParameters n)) (z : Vec k (FlagFrameLength n s)) :
    z ∈ incidenceFibre (flagChartEquations c) (flagChartOpen c) t ↔
      flagFrameTests (flagCubicModel t) (flagBasisEntries z) (flagQuadricEntries z) (flagNormalEntries z) c.1 ∧
        flagRankValue c z ≠ 0 := by
  let φ := eval₂Hom (Int.castRingHom k) (Fin.append t z)
  have params : φ ∘ flagParameterVariables n s = t := by
    ext i; simp [φ,flagParameterVariables]
  have vars : φ ∘ flagWitnessVariables n s = z := by
    ext i; simp [φ,flagWitnessVariables]
  change ((∀ f ∈ flagChartEquations c, φ f = 0) ∧ ∀ f ∈ flagChartOpen c, φ f ≠ 0) ↔ _
  simp only [flagChartEquations,flagChartOpen,List.forall_mem_map,Finset.mem_toList,
    Finset.mem_univ,true_implies,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    flagTestValue_map,flagCubicModel_map,params,vars,flagRankValue_map,flagTestValue_iff]

end DimensionGrowth
