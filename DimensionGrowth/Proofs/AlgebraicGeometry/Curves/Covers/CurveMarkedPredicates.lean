/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Divisors.CurveOrderedDivisorCoordinates
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! Boolean predicates and quantification of ordered affine marks. A test
works in any ambient tuple of scalar coordinates, including repeated
coordinates. Existential quantification only ranges over actual chart points. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.CurveMarkedPredicates
variable {k : Type} [Field k] [IsAlgClosed k] {m n : ℕ}

def Cut (P : Vec k m → Prop) : Prop := ∃ b, complexity {v | P v} b

theorem Cut.congr {P Q : Vec k m → Prop} (hp : Cut P) (eq : ∀ v, P v ↔ Q v) : Cut Q := by
  exact (show P = Q from funext fun v ↦ propext (eq v)) ▸ hp

theorem Cut.and {P Q : Vec k m → Prop} (hp : Cut P) (hq : Cut Q) : Cut (fun v ↦ P v ∧ Q v) := by
  obtain ⟨_,h⟩ := hp
  obtain ⟨_,g⟩ := hq
  exact ⟨_,h.inter g⟩

theorem Cut.not {P : Vec k m → Prop} (hp : Cut P) : Cut (fun v ↦ ¬P v) := by
  obtain ⟨b,h⟩ := hp
  obtain ⟨_,c⟩ := constructibleComplement_bound m b
  exact ⟨_,c k _ h⟩

theorem Cut.some {ι : Type} [Finite ι] {P : ι → Vec k m → Prop} (h : ∀ i, Cut (P i)) :
    Cut (fun v ↦ ∃ i, P i v) := by
  classical
  let := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  choose b hb using h
  let bound := Finset.univ.sup b
  have c := complexity_iUnion_fin (fun j ↦ {v | P (e.symm j) v}) (b := bound)
    (fun j ↦ (hb _).enlarge (Finset.le_sup (Finset.mem_univ (e.symm j))))
  refine ⟨m+Fintype.card ι*bound,?_⟩
  convert c using 1
  ext v
  simpa using (e.symm.surjective.exists (p := fun i ↦ P i v))

theorem Cut.all {ι : Type} [Finite ι] {P : ι → Vec k m → Prop} (h : ∀ i, Cut (P i)) :
    Cut (fun v ↦ ∀ i, P i v) :=
  (Cut.some (fun i ↦ (h i).not)).not.congr (fun v ↦ by simp)

theorem Cut.coords {P : Vec k n → Prop} (h : Cut P) (r : Fin n → Fin m) :
    Cut (fun v ↦ P (v ∘ r)) := by
  let L : Vec k m →ₗ[k] Vec k n :=
    { toFun := fun v ↦ v ∘ r, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  obtain ⟨_,h⟩ := h
  exact ⟨_,complexity_linearPullback L h⟩

theorem Cut.project {P : Vec k (m+n) → Prop} (h : Cut P) :
    Cut (fun x ↦ ∃ y : Vec k n, P (Fin.append x y)) := by
  obtain ⟨b,h⟩ := h
  obtain ⟨bound,c⟩ := constructibleCoordinateImage_bound (m+n) m b (Fin.castAdd n)
  refine ⟨bound,?_⟩
  convert c k _ h using 1
  ext v
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨Fin.append v y,hy,funext fun i ↦ Fin.append_left ..⟩
  · rintro ⟨z,hz,rfl⟩
    refine ⟨back z,?_⟩
    change P (Fin.append (fun i ↦ z (i.castAdd n)) (fun j ↦ z (j.natAdd m)))
    rwa [Fin.append_castAdd_natAdd]

theorem Cut.zero (F : Poly k m) : Cut (fun v ↦ eval v F = 0) := by
  let U : Chart k m := ⟨[F],[]⟩
  obtain ⟨b,h⟩ := U.exists_bound
  refine ⟨m+b+1,?_⟩
  simpa [U,Chart.carrier] using Chart.complexity_carrier h

variable {Y : Type} (point : Y → Vec k n)
variable {ι : Type}

/-- A predicate on marks can be tested in any specified ambient rows. -/
def Test (P : (ι → Y) → Prop) : Prop := ∀ (m : ℕ) (r : ι → Fin n → Fin m),
  ∃ Q : Vec k m → Prop, Cut Q ∧ ∀ v (y : ι → Y),
    (∀ i j, v (r i j) = point (y i) j) → (Q v ↔ P y)

variable {point} {P Q : (ι → Y) → Prop}

theorem Test.congr (h : Test point P) {H : (ι → Y) → Prop} (eq : ∀ y, P y ↔ H y) :
    Test point H := by
  intro m r
  obtain ⟨f,c,h⟩ := h m r
  exact ⟨f,c,fun v y hy ↦ (h v y hy).trans (eq y)⟩

theorem Test.and (h : Test point P) (g : Test point Q) : Test point (fun y ↦ P y ∧ Q y) := by
  intro m r
  obtain ⟨a,ca,ha⟩ := h m r
  obtain ⟨b,cb,hb⟩ := g m r
  exact ⟨_,ca.and cb,fun v y eq ↦ and_congr (ha v y eq) (hb v y eq)⟩

theorem Test.not (h : Test point P) : Test point (fun y ↦ ¬P y) := by
  intro m r
  obtain ⟨a,c,h⟩ := h m r
  exact ⟨_,c.not,fun v y eq ↦ not_congr (h v y eq)⟩

theorem Test.some {J : Type} [Finite J] {H : J → (ι → Y) → Prop} (h : ∀ j, Test point (H j)) :
    Test point (fun y ↦ ∃ j, H j y) := by
  intro m r
  choose a c h using fun j ↦ h j m r
  exact ⟨_,Cut.some c,fun v y eq ↦ exists_congr fun j ↦ h j v y eq⟩

theorem Test.all {J : Type} [Finite J] {H : J → (ι → Y) → Prop} (h : ∀ j, Test point (H j)) :
    Test point (fun y ↦ ∀ j, H j y) := by
  intro m r
  choose a c h using fun j ↦ h j m r
  exact ⟨_,Cut.all c,fun v y eq ↦ forall_congr' fun j ↦ h j v y eq⟩

theorem Test.subst (h : Test point P) {J : Type} (s : ι → J) :
    Test point (fun y : J → Y ↦ P (y ∘ s)) := by
  intro m r
  obtain ⟨a,c,h⟩ := h m (r ∘ s)
  exact ⟨a,c,fun v y eq ↦ h v (y ∘ s) (fun i j ↦ eq (s i) j)⟩

theorem Test.equal (inj : Function.Injective point) (i j : ι) :
    Test point (fun y : ι → Y ↦ y i = y j) := by
  intro m r
  refine ⟨_,Cut.all (fun z ↦ Cut.zero (X (r i z) - X (r j z))),?_⟩
  intro v y eq
  simp only [map_sub,eval_X,sub_eq_zero,eq]
  exact ⟨fun h ↦ inj (funext h),fun h _ ↦ h ▸ rfl⟩

variable (chart : Cut (fun x : Vec k n ↦ x ∈ Set.range point))
include chart in
/-- Existential quantification in finitely many new chart marks. -/
theorem Test.existsMarks {d : ℕ} {H : (ι ⊕ Fin d → Y) → Prop} (h : Test point H) :
    Test point (fun y : ι → Y ↦ ∃ z : Fin d → Y, H (Sum.elim y z)) := by
  intro m r
  let extRows : ι ⊕ Fin d → Fin n → Fin (m+d*n) := Sum.elim
    (fun i j ↦ (r i j).castAdd (d*n)) (fun i j ↦ (finProdFinEquiv (i,j)).natAdd m)
  obtain ⟨a,c,h⟩ := h (m+d*n) extRows
  let valid (v : Vec k (m+d*n)) := ∀ i : Fin d,
    (fun j ↦ v ((finProdFinEquiv (i,j)).natAdd m)) ∈ Set.range point
  have cv : Cut valid := Cut.all (fun i ↦ chart.coords (fun j ↦ (finProdFinEquiv (i,j)).natAdd m))
  refine ⟨_,(c.and cv).project,?_⟩
  intro v y eq
  constructor
  · rintro ⟨z,ha,hv⟩
    choose w hw using hv
    refine ⟨w,(h (Fin.append v z) (Sum.elim y w) ?_).mp ha⟩
    rintro (i|i) j
    · exact (Fin.append_left ..).trans (eq i j)
    · exact (congrFun (hw i) j).symm
  · rintro ⟨w,hw⟩
    let z (a : Fin (d*n)) := point (w (finProdFinEquiv.symm a).1) (finProdFinEquiv.symm a).2
    have hz (i : Fin d) (j : Fin n) : Fin.append v z ((finProdFinEquiv (i,j)).natAdd m) = point (w i) j := by
      simp only [Fin.append_right,z,Equiv.symm_apply_apply]
    refine ⟨z,(h (Fin.append v z) (Sum.elim y w) ?_).mpr hw,fun i ↦ ⟨w i,funext fun j ↦ (hz i j).symm⟩⟩
    rintro (i|i) j
    · exact (Fin.append_left ..).trans (eq i j)
    · exact hz i j

/-- Import a predicate known constructible in its standard flattened coordinates. -/
theorem Test.of_flat {d : ℕ} (R : (Fin d → Y) → Prop) (inj : Function.Injective point)
    (cut : Cut (fun v ↦ v ∈ (fun y : Fin d → Y ↦ fun j : Fin (d*n) ↦
      point (y (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2) '' {y | R y})) :
    Test point R := by
  intro m r
  let select (j : Fin (d*n)) := r (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  refine ⟨_,cut.coords select,?_⟩
  intro v y eq
  constructor
  · rintro ⟨z,hz,h⟩
    have zy : z = y := by
      funext i
      apply inj
      funext j
      simpa only [select,Function.comp_apply,Equiv.symm_apply_apply,eq] using congrFun h (finProdFinEquiv (i,j))
    exact zy ▸ hz
  · exact fun hy ↦ ⟨y,hy,funext fun j ↦ (eq ..).symm⟩

end DimensionGrowth.CurveMarkedPredicates
