/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalGenericPair
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalScalarCodimension
import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalGenericRankRows
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightGroundPencil
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilCommonRadicalOutput
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow

/-! The finite-centre estimate of the count for pencils with moving radicals in the original frequency and
displacement coordinates. The coefficient and field are chosen after the
row complexity. In particular this handles every generic rank when the
common radical has at least two independent outputs. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil RegularRadical MovingEightPair

theorem finiteCentreRows (N r : ℕ) (four : 4≤r) (size : N≤3*r) (A : ℝ) (nn : 0≤A) :
    ∃ (C : ℝ) (d : ℕ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (ψ : AddChar k ℂ),ψ≠1 → ringChar k≠2 → ∀ (F : Poly k (N+2)),F.IsHomogeneous 3 →
      ∀ (P : Pencil k N), (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+
        dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
      ∀ (mask keep : Vec k 2 → Prop) (I : Fin r ↪ Fin N),
        (∀ t,keep t → (P.matrix t).rank=r) → (∀ t,keep t → ((P.matrix t).submatrix I I).det≠0) →
        (∀ σ : k,σ≠0 → ∀ v : Vec k N,((commonCentres P keep σ v).card:ℝ)≤A) →
        fitsFifth (fun z : Vec k ((N+2)+(N+2)) ↦ if front z=0 then 0 else genericPart ψ F mask keep (front z) (back z)) C d := by
  let β := (N:ℝ)-r/2
  let j := N-(r+2)
  have size' : (N:ℝ)≤3*r := by exact_mod_cast size
  have four' : (4:ℝ)≤r := by exact_mod_cast four
  have budget₀ : 6*(β-1)≤5*((N+2:ℕ):ℝ)-16 := by dsimp [β];push_cast;linarith
  have budget₁ : 6*β-j≤5*((N+2:ℕ):ℝ)-16 := by
    by_cases nonneg : r+2≤N
    · simp only [j,Nat.cast_sub nonneg,Nat.cast_add,Nat.cast_ofNat,β];linarith
    · have hi : (N:ℝ)≤r+2 := by exact_mod_cast (by omega : N≤r+2)
      rw [show j=0 by dsimp [j];omega];dsimp [β];push_cast;linarith
  obtain ⟨b,small⟩ := columnScalarFibre_complexity N r
  obtain ⟨C,d,nc,proj⟩ := scalarPlaneAverage_fitsFifth projectScalarStrata (N+2) b j (by dsimp [j];omega)
    (β-1) β A nn budget₀ budget₁
  refine ⟨C,d,nc,?_⟩
  intro k _ _ _ _ ψ nt odd F hom P model mask keep I rank minor cap
  let ι := algebraMap k (Alg k)
  let S := columnScalarFibre (P.mapCoefficients ι) I (geometric F)
  let T (z : Vec k ((N+2)+(N+2))) := genericPairTerm ψ F mask keep (front z) (back z)
  have actual z : scalarPlaneAverage (T z)=genericPart ψ F mask keep (front z) (back z) :=
    (genericPart_eq_average ..).symm
  have est := proj k S T (small _ _ I _ (hom.map ι)) (columnScalarFibre_codimension _ I _ (hom.map ι))
    (fun z ↦ by rw [actual];exact genericCentre_bound ψ nt odd hom P model mask keep rank A nn cap _ _)
    (fun z a ↦ by rw [sub_add_cancel];exact genericPairTerm_bound ψ nt odd hom P model mask keep rank A nn cap _ _ a)
    (fun z a out ↦ by
      have zero : T z a=0 := by
        by_contra nz
        have mem := genericPairTerm_support ψ nt odd hom P model mask keep rank I minor (front z) (back z) a nz
        rw [show Fin.append (front (n:=N+2) z) (back (m:=N+2) z)=z from Fin.append_castAdd_natAdd] at mem
        exact out (columnScalarFibre_map I F P z a mem)
      rw [zero,norm_zero];exact mul_nonneg nn (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  apply est.of_norm_le
  intro z
  rw [actual]
  split_ifs <;> simp

/-- On the principal chart the active common-radical output gives the
finite-centre rows in all widths and ranks as soon as f≥2. -/
theorem twoCommonOutputRows (N r : ℕ) (four : 4≤r) (size : N≤3*r) :
    ∃ (C : ℝ) (d : ℕ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (ψ : AddChar k ℂ),ψ≠1 → ringChar k≠2 → ∀ (F : Poly k (N+2)),F.IsHomogeneous 3 → effective F=N+2 →
      ∀ (P : Pencil k N), (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+
        dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
      ∀ (mask keep : Vec k 2 → Prop) (I : Fin r ↪ Fin N),
        (∀ t,keep t → (P.matrix t).rank=r) → (∀ t,keep t → ((P.matrix t).submatrix I I).det≠0) →
        2≤finrank k P.commonRadical → (∀ t,keep t → ∃ a∈P.commonRadical,eval t (radicalOutput P a)≠0) →
        fitsFifth (fun z : Vec k ((N+2)+(N+2)) ↦ if front z=0 then 0 else genericPart ψ F mask keep (front z) (back z)) C d := by
  obtain ⟨C,d,nc,rows⟩ := finiteCentreRows N r four size 4 (by norm_num)
  refine ⟨C,d,nc,?_⟩
  intro k _ _ _ _ ψ nt odd F hom full P model mask keep I rank minor two active
  apply rows k ψ nt odd F hom P model mask keep I rank minor
  let E := splitEndpointCoordinates k N 2
  have frame : P.hasModel F := ⟨E.toLinearMap,E.surjective,fun x ↦ by
    have h := model (E x).1 (E x).2
    change eval (E.symm (E x)) F=_ at h
    rwa [E.symm_apply_apply] at h⟩
  have independent := P.commonRadical_output_ne_zero_of_translations (fun v ↦ vertex_of_cubic_translations hom v) full frame
  intro σ nz v
  exact_mod_cast commonCentres_card_four P keep active two independent nz v

end DimensionGrowth.MovingRadical
