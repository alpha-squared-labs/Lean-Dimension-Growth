/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseFixedFrameTests
import Mathlib.Algebra.Order.Antidiag.Finsupp

/-! Coordinates of a rational frame with fixed homogeneous degrees.
Every coefficient variable occurs in the decoded polynomial, so fixing
the matrix, six quadrics and residual fixes the entire parameter tuple. -/

public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

private def frameTerms (d : ℕ) : Finset (Fin 4 →₀ ℕ) := Finset.univ.finsuppAntidiag d

private theorem frameTerms_mem {d : ℕ} (a : Fin 4 →₀ ℕ) : a∈frameTerms d ↔ a.degree=d := by
  simp [frameTerms,Finsupp.degree_eq_sum]

private def frameForm {R : Type} [CommRing R] {d : ℕ} (a : frameTerms d → R) : Poly R 4 :=
  ∑ i,monomial i.val (a i)

private theorem frameForm_homogeneous {R : Type} [CommRing R] {d : ℕ} (a : frameTerms d → R) :
    (frameForm a).IsHomogeneous d :=
  (homogeneousSubmodule (Fin 4) R d).sum_mem (fun i _ ↦ isHomogeneous_monomial _ ((frameTerms_mem _).mp i.property))

private theorem frameForm_coeff {R : Type} [CommRing R] {d : ℕ} (a : frameTerms d → R) (i : frameTerms d) :
    (frameForm a).coeff i.val=a i := by simp [frameForm,coeff_monomial]

private theorem frameForm_recover {R : Type} [CommRing R] {d : ℕ} (g : Poly R 4) (h : g.IsHomogeneous d) :
    frameForm (fun i : frameTerms d ↦ g.coeff i.val)=g := by
  rw [frameForm,Finset.sum_coe_sort _ (fun i ↦ monomial i (g.coeff i))]
  have supp : g.support⊆frameTerms d := by
    intro a ha
    rw [frameTerms_mem,Finsupp.degree_eq_weight_one]
    exact h (mem_support_iff.mp ha)
  exact (Finset.sum_subset supp (fun i _ off ↦ by rw [notMem_support_iff.mp off,map_zero])).symm.trans
    (support_sum_monomial_coeff _)

private theorem frameForm_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    {d : ℕ} (a : frameTerms d → R) : map φ (frameForm a)=frameForm (φ ∘ a) := by simp [frameForm,map_monomial]

private abbrev FrameParameter (n : ℕ) := (Fin (6+4) × Fin n) ⊕ (Fin 6 × frameTerms 2) ⊕ frameTerms 3

def finiteBaseParameterCount (n : ℕ) : ℕ := Fintype.card (FrameParameter n)

abbrev FiniteBaseFrameTriple (R : Type) [CommRing R] (n : ℕ) :=
  Matrix (Fin (6+4)) (Fin n) R × (Fin 6 → Poly R 4) × Poly R 4

private def frameParameterEquiv (n : ℕ) : FrameParameter n ≃ Fin (finiteBaseParameterCount n) := Fintype.equivFin _

def finiteBaseFrameEncode {R : Type} [CommRing R] {n : ℕ} (d : FiniteBaseFrameTriple R n) : Vec R (finiteBaseParameterCount n) :=
  let data : FrameParameter n → R := Sum.elim (fun ij ↦ d.1 ij.1 ij.2)
    (Sum.elim (fun ia ↦ (d.2.1 ia.1).coeff ia.2.val) (fun a ↦ d.2.2.coeff a.val))
  data ∘ (frameParameterEquiv n).symm

def finiteBaseFrameDecode {R : Type} [CommRing R] {n : ℕ} (y : Vec R (finiteBaseParameterCount n)) : FiniteBaseFrameTriple R n :=
  let atSlot := y ∘ frameParameterEquiv n
  (fun i j ↦ atSlot (.inl (i,j)),fun i ↦ frameForm (fun a ↦ atSlot (.inr (.inl (i,a)))),
    frameForm (fun a ↦ atSlot (.inr (.inr a))))

theorem finiteBaseFrameDecode_injective {R : Type} [CommRing R] {n : ℕ} :
    Function.Injective (finiteBaseFrameDecode (R:=R) (n:=n)) := by
  apply Function.LeftInverse.injective (g:=finiteBaseFrameEncode)
  intro y
  funext j
  obtain ⟨i,rfl⟩ := (frameParameterEquiv n).surjective j
  rcases i with ⟨i,j⟩ | ⟨i,a⟩ | a <;> simp [finiteBaseFrameEncode,finiteBaseFrameDecode,frameForm_coeff]

theorem finiteBaseFrameDecode_encode {R : Type} [CommRing R] {n : ℕ} (d : FiniteBaseFrameTriple R n)
    (hq : ∀ i,(d.2.1 i).IsHomogeneous 2) (hg : d.2.2.IsHomogeneous 3) :
    finiteBaseFrameDecode (finiteBaseFrameEncode d)=d := by
  apply Prod.ext
  · ext i j
    simp [finiteBaseFrameEncode,finiteBaseFrameDecode]
  · apply Prod.ext
    · funext i
      simpa [finiteBaseFrameEncode,finiteBaseFrameDecode] using frameForm_recover (d.2.1 i) (hq i)
    · simpa [finiteBaseFrameEncode,finiteBaseFrameDecode] using frameForm_recover d.2.2 hg

theorem finiteBaseFrameDecode_hom {R : Type} [CommRing R] {n : ℕ} (y : Vec R (finiteBaseParameterCount n)) :
    (∀ i,((finiteBaseFrameDecode y).2.1 i).IsHomogeneous 2) ∧ (finiteBaseFrameDecode y).2.2.IsHomogeneous 3 :=
  ⟨fun _ ↦ frameForm_homogeneous _,frameForm_homogeneous _⟩

theorem finiteBaseFrameDecode_map {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (y : Vec R (finiteBaseParameterCount n)) :
    ((finiteBaseFrameDecode y).1.map φ,fun i ↦ map φ ((finiteBaseFrameDecode y).2.1 i),map φ (finiteBaseFrameDecode y).2.2)=
      finiteBaseFrameDecode (φ ∘ y) := by
  exact Prod.ext rfl (Prod.ext (funext fun _ ↦ frameForm_map φ _) (frameForm_map φ _))

/-- In every pivot chart it suffices to preserve which matrix entries
equal zero and which equal one. The same tests work for all column lists. -/
theorem normalFramePivot_tests {R : Type} [CommRing R] {f t n : ℕ} (A : Matrix (Fin (f+t)) (Fin n) R) :
    ∃ U : Finset R, ∀ (k l : Type) [Field k] [Field l] (φ : R →+* k) (ψ : R →+* l),
      (∀ a∈U,φ a=0 ↔ ψ a=0) → ∀ (u : Fin t → Fin n) (v : Fin f → Fin n),
      normalFramePivot (A.map φ) u v → normalFramePivot (A.map ψ) u v := by
  let H := Finset.univ.image fun ij : Fin (f+t) × Fin n ↦ A ij.1 ij.2
  let U := H∪H.image (·-1)
  refine ⟨U,?_⟩
  intro k l _ _ φ ψ same u v old
  have present (i j) : A i j∈H := Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
  have zero (i j) : φ (A i j)=0 → ψ (A i j)=0 := (same _ (Finset.mem_union_left _ (present i j))).mp
  have one (i j) (h : φ (A i j)=1) : ψ (A i j)=1 := by
    have keep := (same _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (·-1) (present i j)))).mp
    simpa only [map_sub,map_one,sub_eq_zero] using keep (by rw [map_sub,map_one,h,sub_self])
  have delta {r : ℕ} (i j) (b c : Fin r) (h : φ (A i j)=(1:Mat k r) b c) : ψ (A i j)=(1:Mat l r) b c := by
    by_cases bc : b=c
    · simpa only [Matrix.one_apply,bc,ite_true] using one i j (by simpa [Matrix.one_apply,bc] using h)
    · simpa only [Matrix.one_apply,bc,ite_false] using zero i j (by simpa [Matrix.one_apply,bc] using h)
  exact ⟨fun i j ↦ delta _ _ _ _ (old.1 i j),fun i j ↦ zero _ _ (old.2.1 i j),
    fun i j ↦ delta _ _ _ _ (old.2.2 i j)⟩

end DimensionGrowth
