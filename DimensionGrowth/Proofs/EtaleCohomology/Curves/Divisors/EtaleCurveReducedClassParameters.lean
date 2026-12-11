/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Cohomology.EtaleCurveBoundedRepresentatives
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Cohomology.EtaleCurveModTwoDegreeEquiv
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleFiniteKernel

/-! A single bounded set of rigid effective divisors parametrizes the entire
degree-zero class group of a proper geometric curve. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections
open DivisorMoving
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

section Classes
variable {X G : Type} [AddCommGroup G] (p : G →+ WeilDivisor X) (o : X)
local notation "r" => restrictAway o
local notation "Q" => WeilDivisor {x : X // x ≠ o} ⧸ ((r).comp p).range

/-- The punctured class corresponding to a divisor on the complete curve. -/
def divisorParameterClass : WeilDivisor X →+ Q :=
  (QuotientAddGroup.mk' _).comp (r)

/-- The doubled class relation involves only a principal divisor and the marked point. -/
theorem divisorParameterClass_eq_double_iff (A B : WeilDivisor X) :
    divisorParameterClass p o B = 2 • divisorParameterClass p o A ↔
    ∃ (a : G) (t : ℤ), B - 2 • A = p a + t • WeilDivisor.ofPoint o := by
  let q := QuotientAddGroup.mk' ((r).comp p).range
  let D := B - 2 • A
  have rel : q ((r) D) = divisorParameterClass p o B - 2 • divisorParameterClass p o A :=
    by simp only [D,map_sub,map_nsmul]; rfl
  rw [← sub_eq_zero,← rel]
  refine (QuotientAddGroup.eq_zero_iff _).trans ?_
  constructor
  · rintro ⟨a,ha⟩
    have hz : (r) (D-p a) = 0 := (map_sub ..).trans (sub_eq_zero.mpr ha.symm)
    have onlyPoint := eq_point_of_restrictAway_eq_zero o _ hz
    exact ⟨a,_,by change D = _; rw [← onlyPoint]; abel⟩
  · rintro ⟨a,t,h⟩
    have ro : (r) (WeilDivisor.ofPoint o) = 0 :=
      WeilDivisor.pullback_ofPoint_of_notMem_range _ fun ⟨x,h⟩ ↦ x.property h
    exact ⟨a,by change (r) (p a) = (r) (B - 2 • A); rw [h,map_add,map_zsmul,ro,smul_zero,add_zero]⟩

/-- Conditions on effective divisor representatives at the chosen base point. -/
def reducedDivisorParameters (m : ℕ) : Set (WeilDivisor X) :=
  {A | 0 ≤ A ∧ WeilDivisor.degree A ≤ m ∧ A.coeff o = 0 ∧ ∀ a, 0 ≤ A + p a → p a = 0}

/-- Equivalent rigid effective representatives avoiding the base point coincide.
The two divisors may initially have different degrees. -/
theorem reducedDivisorParameters_injective (m : ℕ) :
    Set.InjOn (divisorParameterClass p o) (reducedDivisorParameters p o m) := by
  intro A hA B hB eq
  obtain ⟨Apos,_,Ao,rigA⟩ := hA
  obtain ⟨Bpos,_,Bo,rigB⟩ := hB
  let q := QuotientAddGroup.mk' ((r).comp p).range
  have heq : q ((r) (A-B)) = 0 := by
    change q ((r) A) = q ((r) B) at eq
    rw [map_sub,map_sub,eq,sub_self]
  obtain ⟨a,ha⟩ := (QuotientAddGroup.eq_zero_iff _).mp heq
  let D := A-B-p a
  have sup : (r) D = 0 := (map_sub ..).trans (sub_eq_zero.mpr ha.symm)
  let t := D.coeff o
  have ht : D = t • WeilDivisor.ofPoint o := eq_point_of_restrictAway_eq_zero o D sup
  have rel : A + p (-a) = B + t • WeilDivisor.ofPoint o := by rw [← ht,map_neg]; dsimp [D]; abel
  have pa : p a = 0 := by
    rcases le_total 0 t with pos | neg
    · have z := rigA (-a) (rel ▸ add_nonneg Bpos (zsmul_nonneg (WeilDivisor.ofPoint_nonneg o) pos))
      simpa only [map_neg,neg_eq_zero] using z
    · have rev : B + p a = A + (-t) • WeilDivisor.ofPoint o := by
        rw [neg_zsmul,← ht]; dsimp [D]; abel
      exact rigB a (rev ▸ add_nonneg Apos (zsmul_nonneg (WeilDivisor.ofPoint_nonneg o) (neg_nonneg.mpr neg)))
  have co : t = 0 := by simp [t,D,WeilDivisor.coeff_sub,pa,Ao,Bo]
  have fin := rel
  simpa only [map_neg,pa,neg_zero,co,zero_smul,add_zero] using fin

end Classes

variable {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}} [IsIntegral C]
  (f : C ⟶ Spec (.of k)) [IsProper f] [SmoothOfRelativeDimension 1 f] (dim : topologicalKrullDim C = 1)
local notation "p" => ordinaryClosedPrincipalDivisor C dim
local notation "W" => WeilDivisor (closedPoints C)

include f in
/-- The uniform bound works simultaneously for all degree-zero classes and base points.
Forgetting the ordering of the marked points leaves exactly one divisor per class. -/
theorem geometricCurve_bijective_reducedParameters [IsNoetherian C] :
    ∃ m : ℕ, ∀ o : closedPoints C,
      Set.BijOn (divisorParameterClass (p) o) (reducedDivisorParameters (p) o m) Set.univ := by
  let reg (x : closedPoints C) := smoothCartier_closedPointDVR f x.val x.property
  obtain ⟨m,high⟩ := geometricCurve_uniform_effective_degree f dim reg
  refine ⟨m,fun o ↦ ⟨fun _ _ ↦ Set.mem_univ _,reducedDivisorParameters_injective (p) o m,?_⟩⟩
  intro y _
  let r := restrictAway o
  let q := QuotientAddGroup.mk' (r.comp (p)).range
  obtain ⟨d,hd⟩ := QuotientAddGroup.mk'_surjective (r.comp (p)).range y
  change q d = y at hd
  let D := (degreeZeroPuncture o).symm d
  have base : r D.val = d := (degreeZeroPuncture o).apply_symm_apply d
  have pos := high (D.val + m • WeilDivisor.ofPoint o) (by simp)
  obtain ⟨n,le,A,a,eq,eff,deg,away,_,rig⟩ :=
    ordinaryDegreeZero_minimal_effectiveRepresentative f dim reg D.val D.property o m pos
  refine ⟨A,⟨eff,deg ▸ (by exact_mod_cast le),away,fun z hz ↦
    ordinaryClosedPrincipalDivisor_constant f dim z (rig z hz)⟩,?_⟩
  have ro : r (WeilDivisor.ofPoint o) = 0 :=
    WeilDivisor.pullback_ofPoint_of_notMem_range _ fun ⟨x,h⟩ ↦ x.property h
  have kill : q (r ((p) a)) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨a,rfl⟩
  change q (r A) = y
  simp only [eq,map_add,map_nsmul,ro,smul_zero,add_zero,base,kill,hd]

variable [NeZero (2:k)] [IsNoetherian C] (o : closedPoints C)
local notation "r" => restrictAway o
local notation "Q" => WeilDivisor {x : closedPoints C // x ≠ o} ⧸ ((r).comp (p)).range

include f in
/-- Halving on the punctured class group follows from degree-zero division on the
complete curve. -/
theorem puncturedClass_double_surjective :
    Function.Surjective (nsmulAddMonoidHom (α := Q) 2) := by
  intro y
  let q := QuotientAddGroup.mk' ((r).comp (p)).range
  obtain ⟨d,hd⟩ := QuotientAddGroup.mk'_surjective ((r).comp (p)).range y
  change q d = y at hd
  let D := (degreeZeroPuncture o).symm d
  obtain ⟨A,a,eq⟩ := geometricCurve_ordinaryDegreeZeroDivision f dim D.val D.property
  have base : (r) D.val = d := (degreeZeroPuncture o).apply_symm_apply d
  have hp : q ((r) ((p) a)) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨a,rfl⟩
  refine ⟨q ((r) A),?_⟩
  change 2 • q ((r) A) = y
  have h := congrArg (q.comp (r)) eq
  simpa only [AddMonoidHom.comp_apply,base,map_add,map_nsmul,hp,add_zero,hd] using h.symm

include f in
/-- For the actual étale Picard group it suffices to parametrize bounded rigid
effective divisors with finite multiplicities and to prove constructibility of
their doubled principal-divisor relation. -/
theorem picardTwoTorsion_of_constructible_reducedParameters :
    ∃ m : ℕ, ∀ (n : ℕ) (S : Set (Vec k n)) (A : Vec k n → W),
      Set.MapsTo A S (reducedDivisorParameters (p) o m) →
      Set.SurjOn A S (reducedDivisorParameters (p) o m) →
      (∀ D, {x ∈ S | A x = D}.Finite) →
      (∃ b, complexity {z : Vec k (n+n) | front z ∈ S ∧ back z ∈ S ∧
        ∃ (a : Additive C.functionFieldˣ) (t : ℤ),
          A (front z) - 2 • A (back z) = (p) a + t • WeilDivisor.ofPoint o} b) →
      Finite (nsmulAddMonoidHom (α := Sheaf.H.{0} (etaleUnits C) 1) 2).ker := by
  obtain ⟨m,param⟩ := geometricCurve_bijective_reducedParameters f dim
  refine ⟨m,fun n S A into sur mult graph ↦ ?_⟩
  let c := divisorParameterClass (p) o
  have cover (g : Q) : ∃ x ∈ S, c (A x) = g := by
    obtain ⟨B,hB,hg⟩ := (param o).surjOn (Set.mem_univ g)
    obtain ⟨x,hx,rfl⟩ := sur hB
    exact ⟨x,hx,hg⟩
  have finite (g : Q) : {x ∈ S | c (A x) = g}.Finite := by
    obtain ⟨y,hy,eq⟩ := cover g
    exact (mult (A y)).subset fun x hx ↦ ⟨hx.1,(param o).injOn (into hx.1) (into hy) (hx.2.trans eq.symm)⟩
  have kernel := finite_kernel_of_constructible_graph S (fun x ↦ c (A x)) cover finite
    (nsmulAddMonoidHom (α := Q) 2) (puncturedClass_double_surjective f dim o)
    (by simpa only [nsmulAddMonoidHom_apply,c,divisorParameterClass_eq_double_iff] using graph)
  let w := (smoothCurveWeilClassEtalePicard f dim).symm.trans (weilClassPunctureDegree (p)
    (properCurve_principalDivisor_degree f dim (fun x ↦ smoothCartier_closedPointDVR f x.val x.property)) o)
  let send (x : (nsmulAddMonoidHom (α := Sheaf.H.{0} (etaleUnits C) 1) 2).ker) :
      (nsmulAddMonoidHom (α := Q) 2).ker :=
    ⟨(w x.val).1,congrArg Prod.fst ((map_nsmul w 2 x.val).symm.trans ((congrArg w x.property).trans w.map_zero))⟩
  apply Finite.of_injective send
  intro x y eq
  have zero (z : (nsmulAddMonoidHom (α := Sheaf.H.{0} (etaleUnits C) 1) 2).ker) : (w z.val).2 = 0 := by
    have h := congrArg Prod.snd ((map_nsmul w 2 z.val).symm.trans ((congrArg w z.property).trans w.map_zero))
    change (2:ℕ) • (w z.val).2 = 0 at h
    rw [two_nsmul] at h
    omega
  exact Subtype.ext (w.injective (Prod.ext (congrArg Subtype.val eq) ((zero x).trans (zero y).symm)))

end DimensionGrowth.EtaleCompactSections
