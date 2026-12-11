/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticFibreFrobenius
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticGeometricTorsion
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticComplexCharacterTwist

/-! Compatible integral and finite-level bases for the actual elliptic Tate module.
Lifts of a basis of the first geometric two-torsion space generate all higher
levels. Their unique coordinates converge in the two-adic integers. -/

@[expose] public noncomputable section
open scoped Classical WeierstrassCurve TensorProduct
open Module WeierstrassCurve
namespace DimensionGrowth.EllipticArtinSchreier

variable (A : Type) [AddCommGroup A]

structure CompatibleTateBases where
  integral : Basis (Fin 2) ℤ_[2] (twoAdicTate A)
  level (n : ℕ) : Basis (Fin 2) (ZMod (2^n)) (TwoLevel A n)
  project (n : ℕ) (i : Fin 2) : evaluateLevel A n (integral i) = level n i

variable {A}

private def liftSequence (onto : ∀ n, Function.Surjective (doubleAdd A n)) (u : TwoLevel A 1) :
    (n : ℕ) → TwoLevel A (n+1)
  | 0 => u
  | n+1 => (onto (n+1) (liftSequence onto u n)).choose

private def liftFirst (onto : ∀ n, Function.Surjective (doubleAdd A n)) (u : TwoLevel A 1) :
    twoAdicTate A :=
  ⟨fun | 0 => 0 | n+1 => liftSequence onto u n, fun
    | 0 => Subtype.ext (by
        change (2:ℕ) • (u:A) = 0
        simpa using AddSubgroup.torsionBy.nsmul_iff.mp u.property)
    | n+1 => (onto (n+1) (liftSequence onto u n)).choose_spec⟩

private theorem proj_succ (x : twoAdicTate A) (n : ℕ) :
    (2:ℕ) • ((x.val (n+1)):A) = (x.val n:A) := congrArg Subtype.val (x.property n)

private theorem proj_one (x : twoAdicTate A) (n : ℕ) :
    (2^n:ℕ) • ((x.val (n+1)):A) = (x.val 1:A) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, proj_succ, ih]

private theorem integer_generators (e : Fin 2 → twoAdicTate A)
    (first : ∀ x : A, (2:ℕ) • x = 0 → ∃ a : Fin 2 → ℤ, ∑ i, a i • ((e i).val 1:A) = x)
    (n : ℕ) (x : A) (tors : (2^n:ℕ) • x = 0) :
    ∃ a : Fin 2 → ℤ, ∑ i, a i • ((e i).val n:A) = x := by
  induction n generalizing x with
  | zero =>
    exact ⟨0, by simpa using (show x = 0 by simpa using tors).symm⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih ((2:ℕ) • x) (by simpa only [← mul_smul,pow_succ] using tors)
    let s := ∑ i, a i • ((e i).val (n+1):A)
    have dbl : (2:ℕ) • s = (2:ℕ) • x := by
      dsimp only [s]
      rw [Finset.smul_sum]
      simpa only [smul_comm (2:ℕ) (a _), proj_succ] using ha
    obtain ⟨b,hb⟩ := first (x-s) (by rw [nsmul_sub,dbl,sub_self])
    refine ⟨fun i ↦ a i + b i * ((2^n:ℕ):ℤ),?_⟩
    simp only [add_smul, mul_smul, natCast_zsmul, proj_one, Finset.sum_add_distrib,hb]
    change s + (x-s) = x
    abel

private abbrev levelCombination (e : Fin 2 → twoAdicTate A) (n : ℕ) :=
  Fintype.linearCombination (ZMod (2^n)) (fun i ↦ (e i).val n)

private theorem bijective_level (e : Fin 2 → twoAdicTate A)
    (first : ∀ x : A, (2:ℕ) • x = 0 → ∃ a : Fin 2 → ℤ, ∑ i, a i • ((e i).val 1:A) = x)
    (card : ∀ n, Nat.card (TwoLevel A n) = 4^n) (n : ℕ) :
    Function.Bijective (levelCombination e n) := by
  apply Function.Surjective.bijective_of_nat_card_le
  · intro x
    obtain ⟨a,ha⟩ := integer_generators e first n x.val (AddSubgroup.torsionBy.nsmul_iff.mp x.property)
    refine ⟨fun i ↦ (a i : ZMod (2^n)),Subtype.ext ?_⟩
    simpa [levelCombination, Fintype.linearCombination_apply,Int.cast_smul_eq_zsmul] using ha
  · rw [card, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α:=Fin 2), Fintype.card_fin,
      ← pow_mul, mul_comm n, pow_mul]
    norm_num

private theorem eval_combination (e : Fin 2 → twoAdicTate A) (n : ℕ) (a : Fin 2 → ℤ_[2]) :
    evaluateLevel A n (Fintype.linearCombination ℤ_[2] e a) =
      levelCombination e n (fun i ↦ PadicInt.toZModPow n (a i)) := by
  simp only [levelCombination, Fintype.linearCombination_apply, map_sum, map_smul]
  rfl

private theorem bijective_integral (e : Fin 2 → twoAdicTate A)
    (level : ∀ n, Function.Bijective (levelCombination e n)) :
    Function.Bijective (Fintype.linearCombination ℤ_[2] e) := by
  let L := Fintype.linearCombination ℤ_[2] e
  constructor
  · intro a b h
    funext i
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    apply congrFun ((level n).1 _) i
    rw [← eval_combination, ← eval_combination, h]
  · intro x
    choose v hv using fun n ↦ (level n).2 (x.val n)
    let s (i : Fin 2) (n : ℕ) : ℤ := (v n i).val
    let u (n : ℕ) (i : Fin 2) : ℤ_[2] := s i n
    have equal (n : ℕ) : evaluateLevel A n (L (u n)) = x.val n := by
      rw [eval_combination]
      simpa [u,s] using hv n
    have adjacent (n : ℕ) : evaluateLevel A n (L (u (n+1))) = x.val n :=
      ((L (u (n+1))).property n).symm.trans ((congrArg (doubleLinear A n) (equal (n+1))).trans (x.property n))
    have dvd (i : Fin 2) (n : ℕ) : (2:ℤ)^n ∣ s i (n+1) - s i n := by
      have a := equal n
      have b := adjacent n
      rw [eval_combination] at a b
      have eq := congrFun ((level n).1 (a.trans b.symm)) i
      have div := (ZMod.intCast_eq_intCast_iff_dvd_sub (s i n) (s i (n+1)) (2^n)).mp
        (by simpa only [u,map_intCast] using eq)
      simpa using div
    let a (i : Fin 2) := PadicInt.ofIntSeq (s i) (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (s i) 2 (dvd i))
    have red (n : ℕ) (i : Fin 2) : PadicInt.toZModPow n (a i) = v n i := by
      have eq := PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (s i) 2 (dvd i) n
      simpa only [a,s,Int.cast_natCast,ZMod.natCast_zmod_val] using eq
    refine ⟨a,Subtype.ext (funext fun n ↦ ?_)⟩
    change evaluateLevel A n (L a) = _
    rw [eval_combination]
    simpa only [red] using hv n

private def combinationBasis {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (e : Fin 2 → M) (h : Function.Bijective (Fintype.linearCombination R e)) : Basis (Fin 2) R M :=
  (Pi.basisFun R (Fin 2)).map (LinearEquiv.ofBijective (Fintype.linearCombination R e) h)

private theorem combinationBasis_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (e : Fin 2 → M) (h : Function.Bijective (Fintype.linearCombination R e)) (i : Fin 2) :
    combinationBasis e h i = e i := by
  simp [combinationBasis, Basis.map_apply, Pi.basisFun_apply, Fintype.linearCombination_apply,
    Pi.single_apply, ite_smul]

/-- Lifts of any first-level basis give one integral basis projecting
to a basis at every level, including the trivial level modulo one. -/
theorem compatibleBases_of_card (onto : ∀ n, Function.Surjective (doubleAdd A n))
    (card : ∀ n, Nat.card (TwoLevel A n) = 4^n) : Nonempty (CompatibleTateBases A) := by
  let V := TwoLevel A 1
  let : Module (ZMod 2) V := levelMod A 1
  have : Finite V := Nat.finite_of_card_ne_zero ((card 1).trans_ne (by decide))
  have : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  have rank : finrank (ZMod 2) V = 2 := by
    apply Nat.pow_right_injective (a:=2) (by decide)
    have eq := Module.natCard_eq_pow_finrank (K:=ZMod 2) (V:=V)
    rw [Nat.card_zmod,card] at eq
    exact eq.symm
  let b := Module.finBasisOfFinrankEq (ZMod 2) V rank
  let e (i : Fin 2) := liftFirst onto (b i)
  have first (x : A) (hx : (2:ℕ) • x=0) : ∃ a : Fin 2 → ℤ, ∑ i, a i • ((e i).val 1:A) = x := by
    let P : V := ⟨x,AddSubgroup.torsionBy.nsmul_iff.mpr (by simpa using hx)⟩
    let a (i : Fin 2) : ℤ := (b.repr P i).val
    have sound (i : Fin 2) : a i • b i = (b.repr P i) • b i := by
      rw [← Int.cast_smul_eq_zsmul (ZMod 2)]
      simp [a]
    have sum : ∑ i, a i • b i = P := by simp_rw [sound]; exact b.sum_repr P
    refine ⟨a,?_⟩
    calc
      _ = V.subtype (∑ i, a i • b i) := by rw [map_sum]; simp only [map_zsmul]; rfl
      _ = x := congrArg V.subtype sum
  let level := bijective_level e first card
  let integral := bijective_integral e level
  refine ⟨⟨combinationBasis e integral, fun n ↦ combinationBasis _ (level n), fun n i ↦ ?_⟩⟩
  exact (congrArg (evaluateLevel A n) (combinationBasis_apply e integral i)).trans
    (combinationBasis_apply (R:=ZMod (2^n)) (fun j ↦ (e j).val n) (level n) i).symm

open EllipticQuadraticPointCount (curve)

/-- The geometric Tate module of a smooth odd-characteristic model
`y²=x³+ax²+bx+c` has a basis projecting to bases of its actual
two-power torsion groups over any separably closed field. -/
theorem geometric_compatibleBases {k : Type} [Field k] [DecidableEq k] [IsSepClosed k]
    [NeZero (2:k)] (a b c : k) [(curve a b c).IsElliptic] :
    Nonempty (CompatibleTateBases (curve a b c).toAffine.Point) := by
  apply compatibleBases_of_card
  · intro n P
    have h := EllipticHalving.doubling_fibre_card a b c P.val
    obtain ⟨Q,dbl⟩ := (Nat.card_ne_zero.mp (h.trans_ne (by decide))).1.some
    exact ⟨⟨Q,AddSubgroup.torsionBy.nsmul_iff.mpr (by
      rw [pow_succ,mul_smul,dbl]
      exact AddSubgroup.torsionBy.nsmul_iff.mp P.property)⟩,Subtype.ext dbl⟩
  · intro n
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ AddSubgroup.torsionBy.nsmul_iff)).trans
      (EllipticHalving.twoPower_card a b c n)

variable {k E : Type} [Field k] [Field E] [Algebra k E] [DecidableEq E] [IsSepClosed E] [NeZero (2:E)]

/-- The compatible bases apply after base change of the normalized
Weierstrass model used by the pencil to its geometric generic point
or a geometric smooth fibre. -/
theorem baseChange_compatibleBases (W : WeierstrassCurve k) [W.IsElliptic]
    (normal : W.a₁ = 0 ∧ W.a₃ = 0) : Nonempty (CompatibleTateBases (W⁄E).toAffine.Point) := by
  let V := W⁄E
  have eq : V = curve V.a₂ V.a₄ V.a₆ := by
    ext <;> first | rfl | simp [V,curve,WeierstrassCurve.baseChange,WeierstrassCurve.map,normal.1,normal.2]
  let : (curve V.a₂ V.a₄ V.a₆).IsElliptic := eq ▸ (inferInstanceAs (W.map (algebraMap k E)).IsElliptic)
  change Nonempty (CompatibleTateBases V.toAffine.Point)
  rw [eq]
  exact geometric_compatibleBases _ _ _

/-- The geometric generic or fibre Tate module and its coefficient dual
have rank two for exactly the coefficient objects used in the twist. -/
theorem baseChange_tate_ranks (W : WeierstrassCurve k) [W.IsElliptic] (normal : W.a₁ = 0 ∧ W.a₃ = 0) :
    let T := twoAdicTate (W⁄E).toAffine.Point
    finrank ℤ_[2] T = 2 ∧ finrank Coeff (Coeff ⊗[ℤ_[2]] T) = 2 ∧
      finrank Coeff (Dual Coeff (Coeff ⊗[ℤ_[2]] T)) = 2 := by
  obtain ⟨basis⟩ := baseChange_compatibleBases (E:=E) W normal
  let b := basis.integral.baseChange Coeff
  exact ⟨Module.finrank_eq_card_basis basis.integral,Module.finrank_eq_card_basis b,
    Module.finrank_eq_card_basis b.dualBasis⟩

variable [Fintype k] [Algebra.IsAlgebraic k E]

/-- The two finite-level congruences supplied by the prime-to-characteristic
isogeny degree formula for Frobenius and one minus Frobenius. -/
def higherFrobeniusDeterminants (W : WeierstrassCurve k) (E : Type) [Field E] [Algebra k E]
    [DecidableEq E] [Algebra.IsAlgebraic k E] : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    let F := torsionLevelAction W n (arithmeticFrobenius k E)
    LinearMap.det F = (Fintype.card k : ZMod (2^n)) ∧ LinearMap.det (1-F) = (W.pointCount : ZMod (2^n))

theorem normalized_fibreTrace_modTwo (W : WeierstrassCurve k) [W.IsElliptic]
    (normal : W.a₁ = 0 ∧ W.a₃ = 0) (odd : ringChar k ≠ 2) :
    PadicInt.toZModPow 1 (LinearMap.trace ℤ_[2] _
      ((pointTateAction W).dual (arithmeticFrobenius k E)⁻¹)) = (W.frobeniusTrace : ZMod (2^1)) := by
  obtain ⟨basis⟩ := baseChange_compatibleBases (E:=E) W normal
  exact geometricDualTrace_modTwo W odd basis.integral (basis.level 1) (basis.project 1)

/-- Only the higher degree/determinant identities remain in the trace
comparison on the actual normalized smooth fibres. The rank and
compatibility of bases and the first congruences are proved above. -/
theorem normalized_fibreTrace_of_higherDeterminants (W : WeierstrassCurve k) [W.IsElliptic]
    (normal : W.a₁ = 0 ∧ W.a₃ = 0) (odd : ringChar k ≠ 2)
    (higher : higherFrobeniusDeterminants W E) :
    LinearMap.trace Coeff _ ((extendIntegral (pointTateAction W)).dual (arithmeticFrobenius k E)⁻¹) =
      (W.frobeniusTrace : Coeff) := by
  obtain ⟨basis⟩ := baseChange_compatibleBases (E:=E) W normal
  apply geometricDualTrace_of_torsionDeterminants W basis.integral basis.level basis.project
  intro n
  dsimp only
  rw [frobenius_fixedCount]
  match n with
  | 0 =>
    let : Subsingleton (ZMod (2^0)) := inferInstanceAs (Subsingleton (ZMod 1))
    exact ⟨Subsingleton.elim ..,Subsingleton.elim ..⟩
  | 1 => exact determinants_modTwo W odd (basis.level 1)
  | m+2 =>
    rw [← LinearMap.toMatrix_one (basis.level _),← map_sub,LinearMap.det_toMatrix,LinearMap.det_toMatrix]
    exact higher (m+2) (by omega)

/-- For the *same* Artin–Schreier character on the geometric fibre,
the twisted dual has the desired geometric Frobenius trace after the
coefficient embedding, conditional on the higher torsion determinants. -/
theorem twisted_fibreTrace_of_higherDeterminants {k₀ : Type} [Field k₀] [Fintype k₀]
    [Algebra k₀ k] [Algebra k₀ E] [IsScalarTower k₀ k E]
    (W : WeierstrassCurve k) [W.IsElliptic] (normal : W.a₁ = 0 ∧ W.a₃ = 0) (odd : ringChar k ≠ 2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k₀ ℂ) {r : k} {z : E}
    (root : z ^ Fintype.card k₀ - z = algebraMap k E r)
    (higher : higherFrobeniusDeterminants W E) :
    let χ := ArtinSchreierTwist.character (twoAdicLift ι ψ) root
    let ρ := (extendIntegral (pointTateAction W)).dual
    ι (LinearMap.trace Coeff _ (coefficientTwist ρ χ (arithmeticFrobenius k E)⁻¹)) =
      ψ (Algebra.trace k₀ k r) * (W.frobeniusTrace : ℂ) := by
  let σ := arithmeticFrobenius k E
  let χ := ArtinSchreierTwist.character (twoAdicLift ι ψ) root
  change ι (LinearMap.trace Coeff _ ((χ σ⁻¹ : Coeff) • (extendIntegral (pointTateAction W)).dual σ⁻¹)) = _
  rw [map_smul,smul_eq_mul,map_mul,normalized_fibreTrace_of_higherDeterminants W normal odd higher,map_intCast]
  rw [(twoAdicLift_frobenius ι ψ root).1]

end DimensionGrowth.EllipticArtinSchreier
