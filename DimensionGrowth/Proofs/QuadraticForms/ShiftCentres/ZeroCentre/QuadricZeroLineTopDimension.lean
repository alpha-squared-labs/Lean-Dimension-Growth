/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroLineTopChart
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimension
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! Geometric dimensions of the top incidence on the original parameter
space. The only variables removed by projection are the scalar and the
two tested normal frequencies. -/

public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] {N : ℕ}

private theorem zeroLine_top_dim (S : Set (Vec k (N+3))) (g : Vec k 2) (D : Fin N → Poly k (N+3))
    (A B : Poly k (N+3)) {d e : ℕ} (dimS : affineDim S ≤ ↑d)
    (construct : ∃ b, complexity (quadricZeroLineTopSet S g D A B) b)
    (fibre : ∀ h : Vec k (N+3), (back (m:=N) h) 0 ≠ 0 →
      finrank k ((k ∙ ((fun i ↦ eval h (D i)),eval h A,eval h B)).comap (quadricZeroLineFrequency g h)) ≤ e) :
    affineDim (quadricZeroLineTopSet S g D A B) ≤ ↑(d+e) := by
  let n := N+3
  let Z := quadricZeroLineTopSet S g D A B
  let f (i : Fin n) : Poly k (n+n) := X (i.castAdd n)
  have first (x : Vec k (n+n)) : (fun i ↦ eval x (f i))=front (m:=n) x := funext fun i ↦ eval_X _
  have image : (fun x i ↦ eval x (f i)) '' Z ⊆ S := by
    rintro _ ⟨x,hx,rfl⟩
    change (fun i ↦ eval x (f i))∈S
    rw [first]; exact hx.1
  have slice (h : Vec k n) : dimAtMost {x | x∈Z ∧ ∀ i, eval x (f i)=h i} e := by
    let T := {x | x∈Z ∧ ∀ i, eval x (f i)=h i}
    by_cases off : (back (m:=N) h) 0=0
    · left
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨on,fix⟩
      have eh : front x=h := (first x).symm.trans (funext fix)
      exact on.2.1 (eh ▸ off)
    let W := (k ∙ ((fun i ↦ eval h (D i)),eval h A,eval h B)).comap (quadricZeroLineFrequency g h)
    let F : Fin (n+n) → Poly k (n+0) := Fin.append (C ∘ h) (fun i : Fin n ↦ X (i.castAdd 0))
    have sub : T ⊆ parametrizedImage (W : Set (Vec k n)) F := by
      rintro x ⟨hz,fix⟩
      have eh : front (n:=n) x=h := (first x).symm.trans (funext fix)
      have member : back (m:=n) x ∈ W := by
        obtain ⟨u,eq⟩ := hz.2.2
        apply Submodule.mem_span_singleton.mpr
        exact ⟨u,eh ▸ eq.symm⟩
      refine ⟨back x,member,Fin.elim0,?_⟩
      funext i
      cases i using Fin.addCases with
      | left j =>
        rw [show F (j.castAdd n)=C (h j) from Fin.append_left ..,eval_C]
        exact (congrFun eh j).symm
      | right j =>
        rw [show F (j.natAdd n)=X (j.castAdd 0) from Fin.append_right ..,eval_X,Fin.append_left]
        rfl
    apply dimAtMost_of_affineDim_le
    apply (affineDim_mono sub).trans ((parametrizedImage_dimension (W : Set (Vec k n)) F).trans ?_)
    rw [subspace_affineDim,Nat.cast_zero,add_zero]
    exact_mod_cast fibre h off
  apply (constructible_fibre_dimension Z construct f slice).trans
  rw [Nat.cast_add]
  exact add_le_add_left ((affineDim_mono image).trans dimS) _

theorem quadricZeroLine_topSet_dimension (S : Set (Vec k (N+3))) (g : Vec k 2) (ng : g ≠ 0)
    (D : Fin N → Poly k (N+3)) (A B : Poly k (N+3)) {d : ℕ} (dimS : affineDim S ≤ ↑d)
    (construct : ∃ b, complexity (quadricZeroLineTopSet S g D A B) b) :
    affineDim (quadricZeroLineTopSet S g D A B) ≤ ↑(d+2) :=
  zeroLine_top_dim S g D A B dimS construct (fun h hp ↦ (quadricZeroLine_frequency_dimensions g ng h hp _).2)

theorem quadricZeroLine_topSet_zero_dimension (S : Set (Vec k (N+3))) (g : Vec k 2) (ng : g ≠ 0)
    {d : ℕ} (dimS : affineDim S ≤ ↑d)
    (construct : ∃ b, complexity (quadricZeroLineTopSet (N:=N) S g (fun _ ↦ 0) 0 0) b) :
    affineDim (quadricZeroLineTopSet (N:=N) S g (fun _ ↦ 0) 0 0) ≤ ↑(d+1) := by
  apply zeroLine_top_dim _ _ _ _ _ dimS construct
  intro h hp
  have e : ((fun _ : Fin N ↦ eval h (0 : Poly k (N+3))),eval h (0 : Poly k (N+3)),eval h (0 : Poly k (N+3)))=0 := by
    simp; rfl
  rw [e,Submodule.span_zero_singleton,Submodule.comap_bot]
  exact (quadricZeroLine_frequency_dimensions g ng h hp 0).1.le

end DimensionGrowth
