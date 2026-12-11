/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothCubicRestrictions
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import Mathlib.Combinatorics.Nullstellensatz

/-! Uniform equations for the open set of graph sections of the expected
intersection dimension. The equations may have geometric coefficients, but
the graph can be chosen from the same integer grid in large characteristic. -/

@[expose] public noncomputable section
open MvPolynomial Module Matrix
open scoped Classical
namespace DimensionGrowth

/-- A polynomial with geometric coefficients can be tested on the prime
subfield grid once its total degree is below the residue characteristic. -/
theorem positiveChar_boundedPolynomialValue {k : Type*} [Field k] {n d : ℕ}
    (F : Poly k n) (nz : F≠0) (deg : F.totalDegree≤d) (large : d<ringChar k) :
    ∃ u : Fin n → Fin (d+1), eval (fun i ↦ ((u i).val:k)) F≠0 := by
  let T := Finset.univ.image (fun a : Fin (d+1) ↦ (a.val:k))
  have inj : Function.Injective (fun a : Fin (d+1) ↦ (a.val:k)) := by
    intro a b h
    exact Fin.ext (CharP.natCast_injOn_Iio k (ringChar k) (show a.val<ringChar k by omega)
      (show b.val<ringChar k by omega) h)
  have card : T.card=d+1 := by simp [T,Finset.card_image_of_injective _ inj]
  by_contra! all
  apply nz
  apply eq_zero_of_eval_zero_at_prod_finset F (fun _ ↦ T)
    (fun j ↦ card ▸ Nat.lt_succ_of_le ((F.degreeOf_le_totalDegree j).trans deg))
  intro x hx
  choose u _ hu using fun i ↦ Finset.mem_image.mp (hx i)
  exact (funext hu : (fun i ↦ ((u i).val:k))=x) ▸ all u

/-- One bounded-degree nonvanishing test simultaneously cuts out the large
fibres in a finite list of marked incidences. -/
theorem boundedFibrePolynomial {h : ℕ} (n b d : ℕ) (I : Type) [Fintype I] (pos : 0<h) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] (Z : I → Chart k (h+n)),
      (∀ i,(Z i).bounded b) → (∀ i,dimAtMost (Z i).carrier (h+d:ℕ)) →
      ∃ P : Poly k h, P≠0 ∧ P.totalDegree≤D ∧ ∀ W, eval W P≠0 →
        ∀ i,dimAtMost {x | Fin.append W x∈(Z i).carrier} d := by
  obtain ⟨c,large⟩ := largeFibreCover h n (h+n+b+1) (h-1) d
  refine ⟨Fintype.card I*(c*c),?_⟩
  intro k _ _ Z bounded dim
  choose Y cz dy sub using fun i ↦ large k (Z i).carrier (Chart.complexity_carrier (bounded i)) (by
    rw [show h-1+(d+1)=h+d by omega];exact dim i)
  choose P nz deg van using fun i ↦ bounded_equation_of_dim_lt (Y i) (cz i) (dy i) (by omega)
  refine ⟨∏ i,P i,Finset.prod_ne_zero_iff.mpr (fun i _ ↦ nz i),
    (totalDegree_finsetProd ..).trans ((Finset.sum_le_sum (fun i _ ↦ deg i)).trans (by simp)),?_⟩
  intro W hit i
  by_contra bad
  rw [map_prod,Finset.prod_ne_zero_iff] at hit
  exact hit i (Finset.mem_univ _) (van i _ (sub i bad))

variable {k : Type} [Field k] {r s n : ℕ}

private def markedPointChart (U : Chart k n) (e : Fin r ⊕ Fin s ≃ Fin n) (i : Fin n) : Chart k (r*s+n) :=
  let p := Fin.natAdd (r*s) (m:=n)
  ((U.meet ⟨[],[X i]⟩).pullCoordinates p).meet (pointIncidenceChart e (Fin.castAdd n) p)

private theorem markedPointChart_mem (U : Chart k n) (e : Fin r ⊕ Fin s ≃ Fin n) (i : Fin n)
    (W : Vec k (r*s)) (x : Vec k n) : Fin.append W x∈(markedPointChart U e i).carrier ↔
    x∈U.carrier ∧ x i≠0 ∧ x∈chartSection e W := by
  rw [markedPointChart,Chart.meet_mem,Chart.pullCoordinates_mem,Chart.meet_mem,pointIncidenceChart_mem]
  simp [Chart.carrier,Function.comp_def,and_assoc]

private theorem markedPointChart_bounded {b : ℕ} {U : Chart k n} (bound : U.bounded b)
    (e : Fin r ⊕ Fin s ≃ Fin n) (i : Fin n) : (markedPointChart U e i).bounded (b+1+(s+2)) := by
  apply Chart.bounded_meet (Chart.bounded_pullCoordinates (Chart.bounded_meet bound ?_) _) (pointIncidenceChart_bounded ..)
  refine ⟨by simp,?_⟩
  intro f hf
  obtain rfl : f=X i := by simpa using hf
  simp

private theorem markedPointChart_dim [IsAlgClosed k] {d : ℕ} (U : Chart k n)
    (e : Fin (r+1) ⊕ Fin s ≃ Fin n) (i : Fin n) (dim : dimAtMost U.carrier (s+d:ℕ)) :
    dimAtMost (markedPointChart U e i).carrier ((r+1)*s+d:ℕ) := by
  obtain ⟨b,hb⟩ := (markedPointChart U e i).exists_bound
  have eq : (r+1)*s+d=(s+d)+((r+1)*s-1*s) := by rw [Nat.add_mul,one_mul];omega
  rw [eq]
  apply incidence_dimension_over_tail _ ⟨_,Chart.complexity_carrier hb⟩ _ dim
  · intro z hz
    have recon : Fin.append (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd ((r+1)*s))=z := Fin.append_castAdd_natAdd
    exact ((markedPointChart_mem U e i _ _).mp (recon.symm ▸ hz)).1
  · intro x
    by_cases zero : x=0
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun W hw ↦
        ((markedPointChart_mem U e i W x).mp hw).2.1 (congrFun zero i))
    let E := Matrix.of (fun _ : Fin 1 ↦ x)
    apply dimAtMost_subset _ (containingChart_geometry e E (linearIndependent_unique_iff.mpr zero)).2
    intro W hw
    exact (containingChart_iff_rows ..).mpr fun _ ↦ ((markedPointChart_mem U e i W x).mp hw).2.2

/-- For a bounded chart of dimension at most s+d, a bounded-degree equation
selects graphs of codimension s meeting it in dimension at most d. -/
theorem graphSection_fibrePolynomial (r s n b d : ℕ) (pos : 0<s) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] (U : Chart k n) (e : Fin (r+1) ⊕ Fin s ≃ Fin n),
      U.bounded b → dimAtMost U.carrier (s+d:ℕ) → ∃ P : Poly k ((r+1)*s), P≠0 ∧ P.totalDegree≤D ∧
      ∀ W, eval W P≠0 → dimAtMost (U.carrier ∩ chartSection e W) d := by
  obtain ⟨D,select⟩ := boundedFibrePolynomial (h:=(r+1)*s) n (b+1+(s+2)) d (Fin n)
    (Nat.mul_pos (Nat.succ_pos r) pos)
  refine ⟨D,?_⟩
  intro k _ _ U e bound dim
  obtain ⟨P,nz,deg,test⟩ := select k (markedPointChart U e) (markedPointChart_bounded bound e)
    (fun i ↦ markedPointChart_dim U e i dim)
  refine ⟨P,nz,deg,?_⟩
  intro W hit
  let T (i : Fin n) := {x | Fin.append W x∈(markedPointChart U e i).carrier}
  have origin : dimAtMost ({0} : Set (Vec k n)) d := dimAtMost_of_affineDim_le _
    ((affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite (Set.finite_singleton _))).trans (by simp))
  apply dimAtMost_subset (T:={0} ∪ ⋃ i,T i) _ (dimAtMost_union origin (dimAtMost_iUnion_fin T (test W hit)))
  rintro x ⟨hx,mem⟩
  by_cases zero : x=0
  · exact Or.inl zero
  obtain ⟨i,hi⟩ : ∃ i,x i≠0 := by by_contra! all;exact zero (funext all)
  exact Or.inr (Set.mem_iUnion.mpr ⟨i,(markedPointChart_mem U e i W x).mpr ⟨hx,hi,mem⟩⟩)

end DimensionGrowth
