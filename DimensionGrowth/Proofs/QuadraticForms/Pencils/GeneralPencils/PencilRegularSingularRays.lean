/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRegularSingularRows
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilTransverseRadical
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroFiniteTables
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularRootLines
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! The singular nonzero normal centres in the count for large regular binary pencils split, on the original
residue-field grid, into at most m distinct punctured rational directions. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.Pencil
open ZeroCentre (regularMember)
variable {k : Type} [Field k] [Fintype k] {m : ℕ}

def rayPiece (ψ : AddChar k ℂ) (F : Poly k (m+2)) (P : Pencil k m) (q : Vec k 2) (h w : Vec k (m+2)) : ℂ :=
  scalarPiece ψ F {x | regularMember P (back x)}
    (fun h x b r ↦ b*r*(b+r)≠0 ∧ ∃ t : k,t≠0 ∧ t • q=back (m:=m) (n:=2) (x+(r/(b+r)) • h)) h w

def singularPiece (ψ : AddChar k ℂ) (F : Poly k (m+2)) (P : Pencil k m) (h w : Vec k (m+2)) : ℂ :=
  scalarPiece ψ F {x | regularMember P (back x)} (fun h x a b ↦
    let t := back (m:=m) (n:=2) (x+(b/(a+b)) • h)
    a*b*(a+b)≠0 ∧ t≠0 ∧ ¬regularMember P t) h w

/-- The distinct rational zeros of the determinant on the projective line. -/
def singularRays (P : Pencil k m) : Finset (Point k 2) :=
  (hypersurface (pencilPolynomial P).det).toFinite.toFinset

theorem mem_singularRays (P : Pencil k m) (γ : Point k 2) :
    γ ∈ singularRays P ↔ (P.matrix γ.rep).det = 0 := by
  rw [singularRays, Set.Finite.mem_toFinset]
  change eval γ.rep (pencilPolynomial P).det = 0 ↔ _
  rw [SixRegular.memberDeterminant_eval]

/-- The degree-m point bound counts only rays over the ground field and counts
each repeated determinant root once. In particular the direction set may be empty. -/
theorem singularRays_card (pos : 0<m) (P : Pencil k m) (reg : P.regular) : (singularRays P).card ≤ m := by
  obtain ⟨_, cap⟩ := zeroDimensional_pointCount _ (hypersurface_dimDegree (d := 0)
    (SixRegular.memberDeterminant_homogeneous P) (SixRegular.memberDeterminant_nonzero P reg) pos)
  rw [idealPoints_span_form] at cap
  simpa only [singularRays, ← Set.ncard_eq_toFinset_card] using cap

private theorem singularRay_indicator (P : Pencil k m) (v : Vec k 2) (z : ℂ) :
    (if v ≠ 0 ∧ ¬regularMember P v then z else 0) =
    ∑ γ ∈ singularRays P, if ∃ a : k, a ≠ 0 ∧ a • γ.rep = v then z else 0 := by
  by_cases nv : v = 0
  · subst v
    have miss (γ : Point k 2) : ¬∃ a : k, a ≠ 0 ∧ a • γ.rep = 0 :=
      fun ⟨_, ha, eq⟩ ↦ smul_ne_zero ha γ.rep_ne_zero eq
    rw [ite_eq_right (fun hit ↦ hit.1 rfl)]
    symm
    exact sum_eq_zero fun γ _ ↦ ite_eq_right (miss γ)
  let δ := Projectivization.mk k v nv
  have ray (γ : Point k 2) : (∃ a : k, a ≠ 0 ∧ a • γ.rep = v) ↔ γ = δ := by
    constructor
    · rintro ⟨a, _, h⟩
      exact (γ.mk_rep.symm.trans ((Projectivization.mk_eq_mk_iff' k ..).mpr ⟨a, h⟩).symm)
    · rintro rfl
      obtain ⟨a, h⟩ := Projectivization.exists_smul_eq_mk_rep k v nv
      change (a : k) • v = δ.rep at h
      exact ⟨(a : k)⁻¹, inv_ne_zero a.ne_zero, by rw [← h, inv_smul_smul₀ a.ne_zero]⟩
  have test : δ ∈ singularRays P ↔ ¬regularMember P v := by
    obtain ⟨a, h⟩ := Projectivization.exists_smul_eq_mk_rep k v nv
    change (a : k) • v = δ.rep at h
    rw [mem_singularRays, ← SixRegular.memberDeterminant_eval, ← h, (SixRegular.memberDeterminant_homogeneous P).eval_smul,
      SixRegular.memberDeterminant_eval, mul_eq_zero, or_iff_right (pow_ne_zero _ a.ne_zero)]
    simp [regularMember]
  simp_rw [ray]
  rw [sum_ite_eq']
  by_cases mem : δ ∈ singularRays P
  · rw [ite_eq_left ⟨nv, test.mp mem⟩, ite_eq_left mem]
  · rw [ite_eq_right (fun hit ↦ mem (test.mpr hit.2)), ite_eq_right mem]

/-- Exact decomposition of the original masked and normalized transform into its
punctured singular rays. Both translated endpoint conditions are preserved termwise. -/
theorem singularPiece_eq_raySum (ψ : AddChar k ℂ) (F : Poly k (m+2)) (P : Pencil k m) (h w : Vec k (m+2)) :
    singularPiece ψ F P h w = ∑ γ ∈ singularRays P, rayPiece ψ F P γ.rep h w := by
  unfold singularPiece rayPiece scalarPiece phaseSum
  rw [← mul_sum]
  apply congrArg (_ * ·)
  rw [sum_comm (s := singularRays P)]
  apply sum_congr rfl
  intro a _
  rw [sum_comm (s := singularRays P)]
  apply sum_congr rfl
  intro b _
  rw [sum_comm (s := singularRays P)]
  apply sum_congr rfl
  intro x _
  let S := {x : Vec k (m+2) | regularMember P (back (m := m) (n := 2) x)}
  let v := back (m := m) (n := 2) (x + (b / (a + b)) • h)
  let z := ψ (a * eval x F + b * eval (x+h) F + dot w x)
  simp only [Set.mem_ofPred_eq]
  change (if appendMask S h x ∧ a*b*(a+b) ≠ 0 ∧ v ≠ 0 ∧ ¬regularMember P v then z else 0) =
    ∑ γ ∈ singularRays P, if appendMask S h x ∧ a*b*(a+b) ≠ 0 ∧ ∃ t : k, t ≠ 0 ∧ t • γ.rep = v then z else 0
  by_cases mask : appendMask S h x
  · by_cases scalars : a*b*(a+b) ≠ 0
    · simpa only [and_iff_right mask, and_iff_right scalars] using singularRay_indicator P v z
    · simp [scalars]
  · simp [mask]

/-- A parallel normal shift contributes zero on a singular ray: already the
first of the two retained endpoints would force transversality. -/
theorem singularRay_parallel_zero (ψ : AddChar k ℂ) (F : Poly k (m+2)) (P : Pencil k m)
    (γ : Point k 2) (sing : γ ∈ singularRays P) (h w : Vec k (m+2))
    (parallel : γ.rep 0 * (back (m:=m) (n:=2) h) 1 - γ.rep 1 * (back (m:=m) (n:=2) h) 0 = 0) : rayPiece ψ F P γ.rep h w = 0 := by
  let p := back (m := m) (n := 2) h
  unfold rayPiece scalarPiece phaseSum
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro a _
  apply sum_eq_zero
  intro b _
  apply sum_eq_zero
  intro x _
  apply ite_eq_right
  rintro ⟨⟨first, _⟩, _, t, _, ht⟩
  let r := b / (a+b)
  have backEq : back (m := m) (n := 2) x = t • γ.rep + (-r) • p := by
    change t • γ.rep = back (m := m) (n := 2) x + r • p at ht
    rw [ht, neg_smul, add_neg_cancel_right]
  change (P.matrix (back (m := m) (n := 2) x)).det ≠ 0 at first
  rw [backEq] at first
  exact transverse_of_regularEndpoint P γ.rep p γ.rep_ne_zero ((mem_singularRays P γ).mp sing) first parallel

/-- Uniform single-ray bounds pass to the full singular piece with a factor m.
Only transverse rational root directions require an estimate. -/
theorem singularPiece_norm_le (pos : 0<m) (ψ : AddChar k ℂ) (F : Poly k (m+2)) (P : Pencil k m) (reg : P.regular)
    (h w : Vec k (m+2)) {C : ℝ} (hC : 0 ≤ C)
    (bound : ∀ γ ∈ singularRays P, γ.rep 0 * (back (m:=m) (n:=2) h) 1 - γ.rep 1 * (back (m:=m) (n:=2) h) 0 ≠ 0 →
      ‖rayPiece ψ F P γ.rep h w‖ ≤ C) : ‖singularPiece ψ F P h w‖ ≤ m*C := by
  rw [singularPiece_eq_raySum]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _γ ∈ singularRays P, C := sum_le_sum fun γ hγ ↦ by
      by_cases apart : γ.rep 0 * (back (m:=m) (n:=2) h) 1 - γ.rep 1 * (back (m:=m) (n:=2) h) 0 = 0
      · simpa [singularRay_parallel_zero ψ F P γ hγ h w apart] using hC
      · exact bound γ hγ apart
    _ ≤ m*C := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast singularRays_card pos P reg) hC

/-- A fifth-scale table for each individual rational determinant root,
with the same bounds for all roots, pencils and residue fields. -/
def SingularRayRows : Prop := by
  classical
  exact ∀ m ≥ 7, ∃ (C : ℝ) (b p₀ : ℕ), ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ (P : Pencil k m) (F : Poly k (m+2)) (ψ : AddChar k ℂ),
    ψ ≠ 1 → geoForm 3 F → P.regular →
    (∀ x : Vec (Alg k) 2, x ≠ 0 → 3 ≤ (x 0 • P.M₀.map (algebraMap k (Alg k)) +
      x 1 • P.M₁.map (algebraMap k (Alg k))).rank) →
    (∀ x, eval x F = quad (P.matrix (back x)) (front x) +
      dot (fun i ↦ eval (back x) (P.b i)) (front x) + eval (back x) P.C) →
    ∀ γ ∈ singularRays P, fitsFifth (n:=m+2) (fun z ↦
      if front z=0 then 0 else rayPiece ψ F P γ.rep (front z) (back z)) C b

private theorem sumRayTables {n : ℕ} (size : 4≤n) {ι : Type} (D : Finset ι)
    (G : ι → Vec k (n+n) → ℂ) {C : ℝ} (nonneg : 0≤C) (b : ℕ)
    (each : ∀ i∈D, fitsFifth (G i) C b) :
    fitsFifth (fun x ↦ ∑ i ∈ D,G i x) (C*D.card) ((n+n)+D.card*b) := by
  induction D using Finset.induction_on with
  | empty =>
    simp only [sum_empty,card_empty,Nat.cast_zero,mul_zero,zero_mul,add_zero]
    let whole : Chart (Alg k) (n+n) := ⟨[],[]⟩
    have cap : complexity (Set.univ : Set (Vec (Alg k) (n+n))) (n+n) :=
      ⟨le_rfl,[whole],by simp; omega,by simp [whole,Chart.bounded],by simp [whole,Chart.carrier]⟩
    have large : (4:ℝ)≤n := by exact_mod_cast size
    refine ⟨[(0,0)],by simp; omega,?_,fun _ ↦ Set.univ,?_,?_⟩
    · intro a ha
      obtain rfl : a=(0,0) := by simpa using ha
      simp only [mul_zero]
      linarith
    · intro a ha
      obtain rfl : a=(0,0) := by simpa using ha
      exact ⟨cap,Or.inr ⟨Nat.zero_le _,by simp [affineDim_univ]⟩⟩
    · intro x; exact ⟨(0,0),by simp,Set.mem_univ _,by simp⟩
  | insert i D fresh ih =>
    have combined := fitsFifth_add nonneg (mul_nonneg nonneg (Nat.cast_nonneg D.card))
      (each i (mem_insert_self i D)) (ih (fun j hj ↦ each j (mem_insert_of_mem hj)))
    simp only [Finset.sum_insert fresh,Finset.card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one,Nat.add_mul,Nat.one_mul]
    convert combined using 1 <;> ring

/-- The full `Claim.pencilRows` implication now needs only one rational singular ray
at a time. The sum over the distinct roots costs at most m in the constant. -/
theorem pencilRows_of_singularRayRows (rays : SingularRayRows) : Claim.pencilRows := by
  apply pencilRows_of_nonzeroSingularCentres
  intro m size
  obtain ⟨C,b,p₀,each⟩ := rays m size
  let A := max C 0
  refine ⟨A*m,((m+2)+(m+2))+m*b,p₀,?_⟩
  intro k _ _ char P F ψ nt geo reg minimum model
  let D := singularRays P
  let G (γ : Point k 2) (z : Vec k ((m+2)+(m+2))) := if front z=0 then 0 else rayPiece ψ F P γ.rep (front z) (back z)
  have cap : D.card≤m := singularRays_card (by omega) P reg
  have sheet (γ) (mem : γ∈D) : fitsFifth (G γ) A b :=
    (each k char P F ψ nt geo reg minimum model γ mem).monoConstant (le_max_left C 0)
  have total := sumRayTables (n:=m+2) (by omega) D G (le_max_right C 0) b sheet
  have bound := (total.monoConstant (mul_le_mul_of_nonneg_left (show (D.card:ℝ)≤m by exact_mod_cast cap)
    (le_max_right C 0))).enlarge (Nat.add_le_add_left (Nat.mul_le_mul_right b cap) ((m+2)+(m+2)))
  convert bound using 2
  rename_i z
  by_cases gone : front (m:=m+2) (n:=m+2) z=0
  · simp [G,gone]
  · simp only [G,gone,ite_false]
    simpa only [singularPiece,ZeroCentre.regularMember,not_ne_iff] using
      (singularPiece_eq_raySum ψ F P (front z) (back z))

end DimensionGrowth.Pencil
