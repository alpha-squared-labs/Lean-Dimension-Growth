/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzPencilCharacterCoinvariants
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzAffinePencilMembers
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzGeometricPencilRealization
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonSchemePointCount
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonConstantStalkTrace
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonArithmeticSchemeTrace

/-! Katz, Lemmas 10–11 and Theorem 15, for the projective family of the
original affine exponential sum. Each point count is taken on the arithmetic
pullback of its proper projection and uses the Frobenius of that member. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Stacks.EtaleCohomology Stacks.Frobenius Stacks.InverseSystem
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 800000
attribute [local instance] MvPolynomial.gradedAlgebra HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable {k : Type} [Field k] {n r : ℕ}

/-- The arithmetic pencil used in the first clause of KATZ, in the coordinates
of the shared specialization matrices. -/
def affinePencil (q f : Poly k n) (v : Vec k n) : ProjectivePencil k n 2 :=
  ProjectivePencil.quadricCubic (affinePencilForm q 2) (affinePencilForm f 3) v
    (affinePencilForm_homogeneous ..) (affinePencilForm_homogeneous ..)

/-- The geometric hypotheses in the first KATZ clause imply flatness of the arithmetic
family and the required bounds on both fibres of every completed trait. -/
theorem affinePencil_traitGeometry (width : 3 < n) (q f : Poly k n) (v : Vec k n)
    (dq : q.totalDegree = 2) (df : f.totalDegree = 3) (nv : v ≠ 0) (b : ℕ)
    (pair : affineDim {x | eval x (atInfinity f) = 0 ∧ eval x (atInfinity q) = 0} = ↑(n-2))
    (cut : affineDim (homogeneousSection (atInfinity q) (atInfinity f) (geometric (linForm v))) = ↑(n-3))
    (bad : dimAtMost (singularCI ![atInfinity q,atInfinity f,geometric (linForm v)]) b)
    (z : Alg k) : (affinePencil q f v).memberGeometry z (n-3) b := by
  obtain ⟨fixed,members⟩ := affinePencil_memberGeometry width q f v dq df nv b pair cut bad
  let hq := affinePencilForm_homogeneous q 2
  let hf := affinePencilForm_homogeneous f 3
  exact ⟨ProjectivePencil.quadricCubic_projection_flat _ _ v hq hf (by omega) fixed (fun t ↦ (members t).1.le),
    ProjectivePencil.quadricCubic_traitGeneric_dimension _ _ v hq hf (by omega) (fun t ↦ (members t).1.le) z,
    ProjectivePencil.quadricCubic_specialSingular_dimension _ _ v hq hf z b (members z).2⟩

/-- From the original hypotheses at infinity alone, specialization is surjective
at n-2+b and bijective above it, where b bounds the fixed singular cone. -/
theorem affinePencil_specialization [Fintype k] (E : EtaleData) (odd : 2 < ringChar k)
    (width : 3 < n) (q f : Poly k n) (v : Vec k n) (dq : q.totalDegree = 2) (df : f.totalDegree = 3)
    (nv : v ≠ 0) (b : ℕ) (cap : b ≤ n-3)
    (pair : affineDim {x | eval x (atInfinity f) = 0 ∧ eval x (atInfinity q) = 0} = ↑(n-2))
    (cut : affineDim (homogeneousSection (atInfinity q) (atInfinity f) (geometric (linForm v))) = ↑(n-3))
    (bad : dimAtMost (singularCI ![atInfinity q,atInfinity f,geometric (linForm v)]) b)
    (z : Alg k) (i : ℕ) (hi : n-2+b ≤ i) :
    let s := E.withGeometricPencilSpecialization.specialization (affinePencilForm q 2) (affinePencilForm f 3) v z i
    Function.Surjective s.map ∧ (n-2+b < i → Function.Bijective s.map) := by
  obtain ⟨fixed,members⟩ := affinePencil_memberGeometry width q f v dq df nv b pair cut bad
  exact ProjectivePencil.quadricCubic_specialization_range E odd (by omega) _ _ v
    (affinePencilForm_homogeneous ..) (affinePencilForm_homogeneous ..) b cap fixed
    (fun t ↦ ⟨(members t).1.le,(members t).2⟩) z i hi

namespace ProjectivePencil
variable (F : ProjectivePencil k n r) (t : k)
local notation "ev" => Polynomial.evalRingHom t
local notation "s" => Spec.map (CommRingCat.ofHom (ev))
local notation "π" => pullback.snd F.projection (s)

private def sectionsOverIso {U V : Scheme.{0}} {u : U ⟶ Spec (.of k)} {v : V ⟶ Spec (.of k)}
    (e : U ≅ V) (h : e.hom ≫ v = u) : EtaleSections u ≃ EtaleSections v where
  toFun x := ⟨x.val ≫ e.hom,by rw [Category.assoc,h,x.property]⟩
  invFun x := ⟨x.val ≫ e.inv,by rw [Category.assoc,← h,e.inv_hom_id_assoc,x.property]⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)

/-- Rational sections of the scheme fibre count precisely the lines satisfying
its specialized homogeneous equations, including for nonreduced members. -/
theorem rationalMemberSections_count [Fintype k] :
    Nat.card (EtaleSections (π)) = (Marmon.projectiveLocus (fun j ↦ map (ev) (F.pencilEquations j))).ncard := by
  let := (ev).toAlgebra
  let R := Polynomial k
  let sections (J : HomogeneousIdeal (homogeneousSubmodule (Fin (n+1)) R)) :=
    EtaleSections (pullback.snd (Proj.toSpecZero (quotientPieces J) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R ((quotientPieces J) 0)))) (s))
  change Nat.card (sections F.ideal) = _
  rw [← F.pencilEquations_ideal]
  let sq := Marmon.fibreBaseProjection_isPullback (S := k) F.pencilEquations F.pencilDegrees F.pencilEquations_homogeneous
  let E := sectionsOverIso sq.isoPullback sq.isoPullback_hom_snd
  exact (Nat.card_congr E.symm).trans (Marmon.projectiveRationalSections_count _ _ _)

local notation "Z" => (pullback F.projection (s) : Scheme.{0})
local notation "site" => BigEtaleSite.ofSet ({(Z)} : Set Scheme.{0})
local notation "X" => (site).obj (Z) (BigEtaleSite.contains_ofSet _ (Set.mem_singleton (Z)))
local notation "cpct" => CompactificationOf.ofProper (π)

local instance : IsNoetherian (Z) := by
  have : IsLocallyNoetherian (Z) := LocallyOfFiniteType.isLocallyNoetherian (π)
  have : CompactSpace (Z) := QuasiCompact.compactSpace_of_compactSpace (π)
  exact {}

local instance : QuasiSeparatedSpace (X).obj := quasiSeparatedSpace_of_quasiSeparated (π)

local notation "line" => LAdicSheaf.constantSystem (site) (X) 2
variable [Fintype k] (p e : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^e)

/-- Alternating geometric Frobenius trace on the rational constant tower of the
arithmetic fibre itself. The definition also covers singular and disconnected fibres. -/
@[no_expose] def rationalMemberEulerTrace : ℚ_[2] :=
  ∑ᶠ i : ℤ, (if Even i then (1 : ℚ_[2]) else -1) *
    LinearMap.trace ℚ_[2] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
      (site) (X) 2 (π) (cpct) (Alg k) (line) i) (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
      (site) (X) 2 (π) (cpct) (Alg k) p e card (line) i).hom

theorem rationalMemberEulerTrace_eq (odd : 2 ≠ p) :
    F.rationalMemberEulerTrace t p e card = ((Marmon.projectiveLocus
      (fun j ↦ map (ev) (F.pencilEquations j))).ncard : ℚ_[2]) := by
  have trace := Marmon.arithmeticSchemeTrace (site) (X) 2 (π) (cpct) (Alg k) p e card odd (line)
  rw [Marmon.constantTower_pointSum, F.rationalMemberSections_count] at trace
  exact trace.symm

end ProjectivePencil

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

section ProperMembers
variable (Q F : Poly k (n+1)) (v : Vec k n) (hq : Q.IsHomogeneous 2) (hf : F.IsHomogeneous 3)
local notation "P" => ProjectivePencil.quadricCubic Q F v hq hf

theorem quadricCubic_rationalMemberLocus (t : k) :
    Marmon.projectiveLocus (fun j ↦ map (Polynomial.evalRingHom t) ((P).pencilEquations j)) =
      PencilSections.properFibre Q F v t := by
  let ev := Polynomial.evalRingHom t
  have comp : ev.comp Polynomial.C = RingHom.id k := RingHom.ext fun _ ↦ Polynomial.eval_C
  have forms : (fun j ↦ map ev ((P).pencilEquations j)) =
      ![Q,F,rename (Fin.castAdd 1) (linForm v) - C t * X (Fin.last n)] := by
    funext i
    fin_cases i
    · change map ev (map Polynomial.C Q) = _
      rw [map_map,comp,map_id]
      rfl
    · change map ev (map Polynomial.C F) = _
      rw [map_map,comp,map_id]
      rfl
    · change map ev (map Polynomial.C (rename (Fin.castAdd 1) (linForm v)) -
        C Polynomial.X * map Polynomial.C (X (Fin.last n))) = _
      rw [map_sub,map_mul,map_C,map_map,comp,map_id,map_X]
      change _ - C (Polynomial.eval t Polynomial.X) * _ = _
      rw [Polynomial.eval_X,map_X]
      rfl
  change Marmon.projectiveLocus (fun j ↦ map ev _) = _
  rw [forms]
  ext x
  change (∀ i, eval x.rep (![_,_,_] i) = 0) ↔ _ ∧ _ ∧ _
  simp only [Fin.forall_fin_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.forall_fin_zero,
    and_true,map_sub,map_mul,eval_C,eval_X,eval_rename,sub_eq_zero]
  have value : eval (x.rep ∘ Fin.castAdd 1) (linForm v) = dot v (front x.rep) := by
    simp only [linForm,dot,map_sum,map_mul,eval_C,eval_X,front,Function.comp_apply]
  rw [value]

/-- The affine chart of any homogeneous quadric and cubic gives the weighted
proper-member trace, even if its dehomogenizations have smaller degrees. -/
theorem quadricCubic_chart_eq_memberTraces [Fintype k] (ψ : AddChar k ℂ) (nt : ψ ≠ 1)
    (p e : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^e) (odd : 2 ≠ p) (ι : ℚ_[2] →+* ℂ) :
    phaseSum ψ {x | eval (Fin.snoc x 1) Q = 0 ∧ eval (Fin.snoc x 1) F = 0} (dot v) =
      ∑ t : k, ψ t * ι ((P).rationalMemberEulerTrace t p e card) := by
  rw [PencilSections.phaseSum_eq_properFibre_sum Q F v ψ hq hf nt]
  simp only [ProjectivePencil.rationalMemberEulerTrace_eq _ _ _ _ _ odd,quadricCubic_rationalMemberLocus,map_natCast]
end ProperMembers

variable (q f : Poly k n) (v : Vec k n)
local notation "P" => affinePencil q f v

/-- The original affine sum is the character-weighted alternating trace of
geometric Frobenius on the actual rational members of its proper pencil. -/
theorem affinePhase_eq_memberTraces [Fintype k] (ψ : AddChar k ℂ) (dq : q.totalDegree ≤ 2)
    (df : f.totalDegree ≤ 3) (nt : ψ ≠ 1) (p e : ℕ) [Fact p.Prime] [CharP k p]
    (card : Fintype.card k = p^e) (odd : 2 ≠ p) (ι : ℚ_[2] →+* ℂ) :
    phaseSum ψ {x | eval x q = 0 ∧ eval x f = 0} (dot v) =
      ∑ t : k, ψ t * ι ((P).rationalMemberEulerTrace t p e card) := by
  rw [affinePhase_eq_homogenizedFibre_sum q f v ψ dq df nt]
  simp only [affinePencil, ProjectivePencil.rationalMemberEulerTrace_eq _ _ _ _ _ odd,quadricCubic_rationalMemberLocus,map_natCast]

/-- Trace estimate on pencils satisfying the specified coefficient condition.
The index b bounds the dimension of the singular locus of each member. -/
def ProperPencilTraceBoundOn (ι : ℚ_[2] →+* ℂ) (n b : ℕ) (C : ℝ) (p₀ : ℕ)
    (good : ∀ (k : Type) [Field k] [Fintype k], ProjectivePencil k n 2 → Prop) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ (Q F : Poly k (n+1)) (v : Vec k n) (hq : Q.IsHomogeneous 2) (hf : F.IsHomogeneous 3)
      (ψ : AddChar k ℂ), ψ ≠ 1 → v ≠ 0 →
    let T := ProjectivePencil.quadricCubic Q F v hq hf
    (∀ z : Alg k, T.memberGeometry z (n-3) b) → good k T →
    ∀ (p e : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^e), 2 ≠ p →
    ‖∑ t : k, ψ t * ι (T.rationalMemberEulerTrace t p e card)‖ ≤ C * residueSize k^(((n-2+b : ℕ) : ℝ)/2)

/-- The proper trace estimate given trivial positive inertia on the rational stalks. -/
abbrev ProperPencilTraceBound (ι : ℚ_[2] →+* ℂ) (n b : ℕ) (C : ℝ) (p₀ : ℕ) : Prop :=
  ProperPencilTraceBoundOn ι n b C p₀ (fun k _ _ T ↦ T.hasTrivialWildAction (ringChar k))

/-- Reduction of the low-dimensional cancellation problem in the root node to
the proper trace estimate for this numerical type. -/
theorem affinePhase_cancellation_of_memberTraces (ι : ℚ_[2] →+* ℂ) (width : 3 < n)
    (a : ℤ) (lo : -1 ≤ a) (C : ℝ) (p₀ : ℕ)
    (bound : ProperPencilTraceBound ι n (a+1).toNat C p₀) :
    ∃ cutoff, AffinePhaseCancellation n C cutoff a := by
  obtain ⟨N,wild⟩ := ProjectivePencil.quadricCubic_wildAction_uniform n
  refine ⟨max (max 2 p₀) N,?_⟩
  intro k _ _ large q f v ψ dq df nt nv F Q L cut pair singular
  have large₀ : max 2 p₀ < ringChar k := (le_max_left ..).trans_lt large
  have odd : 2 < ringChar k := (le_max_left ..).trans_lt large₀
  obtain ⟨e,prime,card⟩ := FiniteField.card k (ringChar k)
  let : Fact (ringChar k).Prime := ⟨prime⟩
  let b := (a+1).toNat
  have hb : (b : ℤ) = a+1 := Int.toNat_of_nonneg (by omega)
  have geom := affinePencil_traitGeometry width q f v dq df nv b pair cut (hb.symm ▸ singular)
  have tame := wild k ((le_max_right ..).trans_lt large) _ _ v (affinePencilForm_homogeneous q 2)
    (affinePencilForm_homogeneous f 3)
  have res := bound k ((le_max_right ..).trans_lt large₀) _ _ v (affinePencilForm_homogeneous q 2)
    (affinePencilForm_homogeneous f 3) ψ nt nv geom tame _ e card odd.ne
  rw [affinePhase_eq_memberTraces q f v ψ dq.le df.le nt _ e card odd.ne ι]
  have exponent : (((n-2+b : ℕ) : ℝ)/2) = ((n : ℝ)-1+a)/2 := by
    have h : (b : ℝ) = (a : ℝ)+1 := by exact_mod_cast hb
    rw [Nat.cast_add,Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast
    linarith
  exact res.trans_eq (by rw [← exponent])

end DimensionGrowth.Katz
