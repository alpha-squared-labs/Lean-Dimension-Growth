/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.GenericHyperplaneBertini

/-! Cubic hypersurfaces over finite fields of odd characteristic and the
resulting global determinant cover over number fields. Every prime ideal
used by the cubic determinant already has residue characteristic greater
than three. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- The cubic point count over odd finite fields, uniformly in the field
and in the geometrically irreducible equation. -/
theorem finiteFieldOddCubic_count (n : ℕ) :
    ∃ C Q : ℝ, 0≤C ∧ 1≤Q ∧ ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → Q ≤ Fintype.card k →
      ∀ F : Poly k ((n+1)+1), F.totalDegree=3 → Irreducible (geometric F) →
      let q := residueSize k
      CardBound {x | eval x F=0} (q^(n+1)+C*q^(((n+1:ℕ):ℝ)-1/2)) := by
  induction n with
  | zero =>
    refine ⟨1216,100,by norm_num,by norm_num,?_⟩
    intro k _ _ char size F deg irr
    have qbig : 100 ≤ Nat.card k := by rw [Nat.card_eq_fintype_card]; exact_mod_cast size
    have three : 3 < Fintype.card k := by rw [Nat.card_eq_fintype_card] at qbig; omega
    have points := finiteField_planeCubic_pointBound 1210 (by norm_num) three
      (fun W ↦ oddWeierstrass_pointCount W char qbig) F deg irr
    simpa only [Nat.zero_add, Nat.cast_one, pow_one,residueSize,
      show (1:ℝ)-1/2=1/2 by norm_num, show (1210:ℝ)+6=1216 by norm_num] using points
  | succ n ih =>
    obtain ⟨c,Q,cp,one,prev⟩ := ih
    obtain ⟨D,test⟩ := finiteFieldGenericHyperplane_test ((n+1)+1) 3 (by decide)
    obtain ⟨b,bp,exceptional⟩ := finiteFieldProperIntersection_count ((n+1)+1) 3
    refine ⟨c+D*b,max Q ((D+1:ℕ):ℝ),by positivity,one.trans (le_max_left ..),?_⟩
    intro k _ _ char large F deg irr
    have degree : 2≤F.totalDegree := by omega
    obtain ⟨P,nz,cap,good⟩ := test k F deg.le ((genericHyperplaneSlice_totalDegree F).trans deg)
      (genericHyperplaneSlice_irreducible degree irr)
    have enough : D+1 ≤ Fintype.card k := by exact_mod_cast (le_max_right ..).trans large
    obtain ⟨w,bad,num,avoid⟩ := finiteFieldPencil_avoid P nz cap enough
    apply finiteField_pencilPointBound (n+1) 3 D (by decide) c b cp bp F w bad num
    · intro t ht
      obtain ⟨d,i⟩ := good (Fin.cons t w) (avoid t ht)
      exact prev k char ((le_max_left ..).trans large) _ (by simpa using d) (by simpa using i)
    · exact fun H hn hd ↦ exceptional k F H irr deg.le hn (hd.trans_eq deg.symm)

/-- In every fixed number field and every positive projective dimension,
the coefficient-sensitive determinant cover for geometrically integral
cubic hypersurfaces is unconditional. -/
theorem projectiveCubicCover (K : Type) [Field K] [NumberField K] (e : ℕ) (dim : 1≤e) :
    projectiveCoverAt K e 3 := by
  apply projectiveCoverAt_of_goodConeCount K e 3 dim (by decide)
  obtain ⟨C,Q,cp,one,count⟩ := finiteFieldOddCubic_count e
  refine ⟨C,Q,cp,one,?_⟩
  intro k _ _ char large F geo
  exact count k (by omega) large F (geo.1.totalDegree (fun z ↦ geo.2.ne_zero (by simp [geometric,z]))) geo.2

end DimensionGrowth
