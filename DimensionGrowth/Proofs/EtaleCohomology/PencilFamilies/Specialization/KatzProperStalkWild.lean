/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Cohomology.KatzStalkGaloisContinuity
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzWildFiniteCoefficients
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzProperStalkFiniteDimension
import TauCeti.AlgebraicGeometry.Sites.Etale.GeometricPoint
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonProperBaseChange
import StacksFrontier.Homology.DerivedIndexing.Basic

/-! The wild action on the actual proper direct image. Finite stalks
are discrete continuous representations. Exactness of the coefficient
sequence lifts triviality at the first precision to all precisions. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.Katz
open EtaleCompactSections EtaleSpecialization AffineEtaleStalk
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard

variable {A K Ω : Type} [CommRing A] [Field K] [Field Ω] [IsSepClosed Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω] (a : A →+* K) {X : Scheme.{0}} (f : X ⟶ Spec (.of A)) [IsProper f]
  (W : Subgroup Gal(Ω/K)) {p : ℕ} [Fact p.Prime]
  (wild : ∀ U : OpenNormalSubgroup W, IsPGroup p (W ⧸ U.toSubgroup)) (odd : 2 ≠ p) (i : ℕ)
local notation "s" => Spec.map (CommRingCat.ofHom ((algebraMap K Ω).comp a))
local notation "Φ" => geometricPoint (Ω := Ω) a
local notation "inc" => Spec.map (CommRingCat.ofHom (algebraMap Ω (AlgebraicClosure Ω)))
local notation "sbar" => ((inc) ≫ (s))
local notation "Y" => (pullback f (sbar) : Scheme.{0})
local notation "R" => ℤ_[2]
local notation "M" => ModuleCat.{0} R
local notation "F" => directImageTower 2 f i
local notation "D" => coefficientTower 2
local notation "P" => (Φ).sheafFiber (A := M)
local notation "C" => constantSheaf X.smallEtaleTopology (M)
local notation "G" => ((etaleBaseChange f).sheafPushforwardContinuous (M) (Spec (.of A)).smallEtaleTopology X.smallEtaleTopology)
local notation "H" => (C) ⋙ (G).rightDerived i
local notation "J" => (H) ⋙ (P)
local notation "B" => Nat.card (Sheaf.H.{0} ((constantSheaf (Y).smallEtaleTopology AddCommGrpCat.{0}).obj (.of (ZMod 2))) i)

private def stalkClosureIso (T : Sheaf (Spec (.of A)).smallEtaleTopology (ModuleCat.{0} ℤ_[2])) :
    (P).obj T ≅ (Scheme.pointSmallEtale (sbar)).sheafFiber.obj T := by
  let u : TauCeti.AlgebraicGeometry.Scheme.GeometricPoint (Spec (.of A)) := ⟨Ω,(s)⟩
  let v : TauCeti.AlgebraicGeometry.Scheme.GeometricPoint (Spec (.of A)) := ⟨AlgebraicClosure Ω,(sbar)⟩
  let m : v ⟶ u := ⟨(inc),rfl⟩
  let h := (TauCeti.AlgebraicGeometry.Scheme.GeometricPoint.toPointFunctor _).map m
  exact asIso (h.sheafFiber.app T)

omit [Algebra.IsAlgebraic K Ω] in
private theorem binaryStalk_card :
    Nat.card ((J).obj ((D).obj (op 0))) = (B) := by
  exact (Nat.card_congr (stalkClosureIso (Ω := Ω) a ((F).obj (op 0))).toLinearEquiv.toEquiv).trans
    (Nat.card_congr (EtaleBaseChange.stalkCyclicCohomologyEquiv f (sbar) 2
      (Marmon.proper_torsionBaseChange f) 0 i).toEquiv)

omit [Algebra.IsAlgebraic K Ω] in
/-- At any fixed precision the action of the whole decomposition group on
the proper stalk has a common exponent prime to a chosen odd prime
exceeding the binary fibre cardinality. -/
theorem properStalk_primeToExponent (small : (B) < p) (odd : 2 ≠ p) (n : ℕ) :
    ∃ e : ℕ, p.Coprime e ∧ ∀ g : Gal(Ω/K), stalkAction a ((F).obj (op n)) (g^e) = 1 := by
  let ρ (T : M) : Gal(Ω/K) →* Module.End (R) ((J).obj T) := stalkAction (Ω := Ω) a ((H).obj T)
  let b := (D).obj (op 0)
  let e₀ := (Nat.card ((J).obj b)).factorial
  have : Finite ((J).obj b) := by
    have := EtaleBaseChange.finite_stalkTower_of_stacks0GLH f (sbar) 2 (Marmon.proper_torsionBaseChange f)
      (EtaleBaseChange.compactFinitenessBoundedBelow_proved _) i (op 0)
    exact Finite.of_equiv _ (stalkClosureIso (Ω := Ω) a ((F).obj (op 0))).toLinearEquiv.symm.toEquiv
  have prime := (Fact.out : p.Prime)
  have base : p.Coprime e₀ := prime.coprime_factorial_of_lt ((binaryStalk_card (Ω := Ω) a f i).trans_lt small)
  have first (g : Gal(Ω/K)) : ρ b (g^e₀) = 1 := finiteAction_factorial (ρ b) g
  have two : p.Coprime 2 := (Nat.coprime_primes prime Nat.prime_two).mpr odd.symm
  change ∃ e : ℕ, p.Coprime e ∧ ∀ g : Gal(Ω/K), ρ ((D).obj (op n)) (g^e) = 1
  induction n with
  | zero => exact ⟨e₀,base,first⟩
  | succ n ih =>
    obtain ⟨e,he,prev⟩ := ih
    let t := (D).obj (op (n+1))
    let r := (D).map (homOfLE (Nat.zero_le (n+1))).op
    obtain ⟨u,_,_,z,ex⟩ := coefficientTower_firstReductions 2 n
    let δ := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives (G)
    have : ((G).rightDerived i).Additive := δ.additive i
    have : (C).Additive := Functor.additive_of_preserves_binary_products _
    have : (P).Additive := Functor.additive_of_preserves_binary_products _
    have exactSeq := δ.exact_map (ex.map_of_exact (C)) i
    let T := ShortComplex.mk u r z
    change ((T.map (C)).map ((G).rightDerived i)).Exact at exactSeq
    have ker := (((T.map (C)).map ((G).rightDerived i)).map (P)).moduleCat_exact_iff_ker_sub_range.mp
      (exactSeq.map (P))
    refine ⟨(e * e₀) * 2^(n+2), (he.mul_right base).mul_right (two.pow_right _), ?_⟩
    intro g
    let h := g^(e * e₀)
    have hb : ρ b h = 1 := by simpa only [h,pow_mul] using first (g^e)
    have hp : ρ ((D).obj (op n)) h = 1 := by
      change ρ _ (g^(e*e₀)) = 1
      rw [Nat.mul_comm e e₀, pow_mul]
      exact prev (g^e₀)
    have natural {V V' : M} (l : V ⟶ V') (x : (J).obj V) :
        (J).map l (ρ V h x) = ρ V' h ((J).map l x) :=
      (ConcreteCategory.congr_hom ((pointMap a h).sheafFiber.naturality ((H).map l)) x).symm
    have stable (x : (J).obj t) : ρ t h (ρ t h x-x) = ρ t h x-x := by
      have red : (J).map r (ρ t h x-x) = 0 := by rw [map_sub,natural,hb,one_apply_eq_self,sub_self]
      obtain ⟨y,hy⟩ := ker red
      change (J).map u y = _ at hy
      rw [← hy,← natural,hp,one_apply_eq_self]
    rw [pow_mul, map_pow]
    apply LinearMap.ext
    intro x
    have ann := (J).congr_map (coefficientTower_annihilator 2 (n+1))
    rw [(J).map_nsmul,(J).map_id,(J).map_zero] at ann
    have kill : 2^(n+2) • (ρ t h x-x) = 0 := ConcreteCategory.congr_hom ann _
    exact (pow_apply_of_fixed_differences (ρ t h) stable _ x).trans (by rw [kill, add_zero]; rfl)

include wild in
omit [Fact p.Prime] in
/-- A pro-p subgroup acts trivially on a finite proper stalk of prime-to-p exponent. -/
theorem properStalkWild_of_primeToExponent (n : ℕ)
    (power : ∃ e : ℕ, p.Coprime e ∧ ∀ g : Gal(Ω/K), stalkAction a ((F).obj (op n)) (g^e) = 1)
    (g : W) :
    stalkAction a ((F).obj (op n)) g.val = 1 := by
  let T := (F).obj (op n)
  let ρ := (stalkAction a T).comp W.subtype
  have : Finite ((P).obj T) := by
    have := EtaleBaseChange.finite_stalkTower_of_stacks0GLH f (sbar) 2 (Marmon.proper_torsionBaseChange f)
      (EtaleBaseChange.compactFinitenessBoundedBelow_proved _) i (op n)
    exact Finite.of_equiv _ (stalkClosureIso (Ω := Ω) a T).toLinearEquiv.symm.toEquiv
  have cont (x : (P).obj T) : IsOpen {w : W | ρ w x = x} :=
    (stalkAction_isOpen_stabilizer a T x).preimage continuous_subtypeVal
  obtain ⟨e,he,all⟩ := power
  obtain ⟨m,hm⟩ := finiteWildAction_power ρ wild cont g
  have common : (ρ g)^e = 1 := (map_pow (stalkAction a T) g.val e).symm.trans (all g.val)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (he.pow_left m)
    (orderOf_dvd_of_pow_eq_one hm) (orderOf_dvd_of_pow_eq_one common))

include wild odd

/-- For characteristic greater than the binary fibre cardinality, every
pro-p subgroup fixes the canonical stalk action at every finite precision. -/
theorem properStalkWild_finite (small : (B) < p) (n : ℕ) (g : W) :
    stalkAction a ((F).obj (op n)) g.val = 1 :=
  properStalkWild_of_primeToExponent a f W wild i n (properStalk_primeToExponent a f i small odd n) g

/-- Triviality on the entire integral inverse limit. -/
theorem properStalkWild_integral (small : (B) < p) (g : W) :
    adicStalkMap 2 (F) (pointMap a g.val) = 𝟙 _ := by
  have all : Functor.whiskerLeft (F) (pointMap a g.val).sheafFiber = 𝟙 ((F) ⋙ (P)) := by
    apply NatTrans.ext
    funext n
    exact ModuleCat.hom_ext (properStalkWild_finite a f W wild odd i small n.unop g)
  change lim.map _ = _
  simp only [all,CategoryTheory.Functor.map_id]
  rfl

/-- Triviality on the rational stalk of the same proper direct image. -/
theorem properStalkWild_rational (small : (B) < p) (g : W) :
    rationalStalkMap 2 (F) (pointMap a g.val) = 𝟙 _ := by
  change (ModuleCat.extendScalars (algebraMap R ℚ_[2])).map (adicStalkMap 2 (F) _) = _
  rw [properStalkWild_integral a f W wild odd i small g,CategoryTheory.Functor.map_id]

end DimensionGrowth.Katz
