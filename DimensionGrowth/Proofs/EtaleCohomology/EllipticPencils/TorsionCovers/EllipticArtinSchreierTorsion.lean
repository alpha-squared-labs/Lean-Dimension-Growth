/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticArtinSchreierCoinvariants
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticTwoPowerAction
public import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Tactic

/-! The Artin–Schreier translations are independent of all geometric
two-power torsion points of the elliptic curve over the function field. -/

@[expose] public noncomputable section
open scoped Classical WeierstrassCurve IntermediateField
open WeierstrassCurve.Affine.Point
namespace DimensionGrowth.EllipticArtinSchreier
variable {k : Type} [Field k]

def pointMotion (W : WeierstrassCurve (RatFunc k)) :
    GeometricGroup k →* Equiv.Perm (W⁄(GenericPoint k)).toAffine.Point where
  toFun g := {
    toFun := WeierstrassCurve.Affine.Point.map g.toAlgHom
    invFun := WeierstrassCurve.Affine.Point.map g.symm.toAlgHom
    left_inv := by intro P;cases P <;> first | rfl | simp [WeierstrassCurve.Affine.Point.map]
    right_inv := by intro P;cases P <;> first | rfl | simp [WeierstrassCurve.Affine.Point.map] }
  map_one' := by ext P;cases P <;> rfl
  map_mul' g h := by ext P;cases P <;> rfl

private theorem coordinateFibre_closed (x : GenericPoint k) (σ : GeometricGroup k) :
    IsClosed {g : GeometricGroup k | g x=σ x} := by
  let H := MulAction.stabilizer (GeometricGroup k) x
  have cl : IsClosed (H : Set (GeometricGroup k)) :=
    OpenSubgroup.isClosed ⟨H,stabilizer_isOpen_of_isIntegral (K:=RatFunc k) x⟩
  convert cl.preimage (continuous_const.mul continuous_id : Continuous (fun g : GeometricGroup k ↦ σ⁻¹*g)) using 1
  ext g
  change g x=σ x ↔ σ.symm (g x)=x
  constructor
  · rintro h;rw [h,σ.symm_apply_apply]
  · intro h;exact σ.symm.injective (h.trans (σ.symm_apply_apply x).symm)

private theorem fixedPoint_closed (W : WeierstrassCurve (RatFunc k)) (P : (W⁄(GenericPoint k)).toAffine.Point) :
    IsClosed {g : GeometricGroup k | pointMotion W g P=P} := by
  cases P with
  | zero =>
    convert (isClosed_univ : IsClosed (Set.univ : Set (GeometricGroup k))) using 1
    exact Set.eq_univ_of_forall fun _ ↦ rfl
  | some x y h =>
    convert (coordinateFibre_closed x 1).inter (coordinateFibre_closed y 1) using 1
    ext g
    exact WeierstrassCurve.Affine.Point.some.injEq .. |>.to_iff

theorem pointMotion_pow (W : WeierstrassCurve (RatFunc k)) (two : (2:GenericPoint k)≠0)
    (a : GeometricGroup k) (n : ℕ) (P : (W⁄(GenericPoint k)).toAffine.Point) (hp : (2^n:ℕ) • P=0) :
    pointMotion W (a^(24^n)) P=P := by
  let E := (W⁄(GenericPoint k)).toAffine.Point
  let F : E →+ E := WeierstrassCurve.Affine.Point.map (W':=W) a.toAlgHom
  let σ := pointMotion W a
  have doublings (z : E) : σ ((2:ℕ) • z)=(2:ℕ) • σ z := F.map_nsmul 2 z
  have zero : σ 0=0 := F.map_zero
  obtain ⟨ft,cap⟩ := elliptic_twoTorsion_finite (W⁄(GenericPoint k)) two
  rw [map_pow]
  exact @powerFixes_torsionLevel E WeierstrassCurve.Affine.Point.instAddCommGroup ft cap σ zero doublings n P hp

/-- Every specified deck translation is achieved by one geometric Galois
automorphism fixing every actual two-power torsion point at once. No
choice of a basis, rank of a Tate module, or reduction classification
of the elliptic curve is required. -/
theorem ellipticTwoPower_AS_independence {p : ℕ} [hp : Fact p.Prime] [CharP k p] (large : 3<p)
    (W : WeierstrassCurve (RatFunc k)) (y : GenericPoint k) (f : GeometricGroup k →* Multiplicative (ZMod p))
    (onto : Function.Surjective f) (move : ∀ g : GeometricGroup k,g y=y+(ZMod.cast (f g).toAdd : GenericPoint k))
    (b : Multiplicative (ZMod p)) : ∃ g : GeometricGroup k,f g=b ∧
      ∀ (n : ℕ) (P : (W⁄(GenericPoint k)).toAffine.Point),(2^n:ℕ) • P=0 → pointMotion W g P=P := by
  let L := GenericPoint k
  let E := (W⁄L).toAffine.Point
  let G := GeometricGroup k
  let : CharP (RatFunc k) p := charP_of_injective_algebraMap (algebraMap k (RatFunc k)).injective p
  let : CharP L p := charP_of_injective_algebraMap (algebraMap (RatFunc k) L).injective p
  have two : (2:L)≠0 := fun h ↦ (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p))
    ((CharP.cast_eq_zero_iff L p 2).mp (by simpa using h))
  have t24 : (24 : ZMod p)≠0 := by
    have a : (2:ZMod p)≠0 := fun h ↦ (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p))
      ((CharP.cast_eq_zero_iff _ p 2).mp (by simpa using h))
    have b : (3:ZMod p)≠0 := fun h ↦ (Nat.not_dvd_of_pos_of_lt (by decide : 0<3) large)
      ((CharP.cast_eq_zero_iff _ p 3).mp (by simpa using h))
    rw [show (24:ZMod p)=2^3*3 by norm_num1]
    exact mul_ne_zero (pow_ne_zero _ a) b
  let D (n : ℕ) := {g : G | f g=b ∧ ∀ P : E,(2^n:ℕ) • P=0 → pointMotion W g P=P}
  obtain ⟨g₀,pre⟩ := onto b
  have fibre : IsClosed {g : G | f g=b} := by
    convert coordinateFibre_closed y g₀ using 1
    ext g
    change f g=b ↔ g y=g₀ y
    rw [move,move,pre,add_right_inj]
    exact ⟨fun h ↦ h ▸ rfl,fun h ↦ Multiplicative.toAdd.injective ((ZMod.castHom dvd_rfl L).injective h)⟩
  have closed (n : ℕ) : IsClosed (D n) := by
    change IsClosed ({g : G | f g=b} ∩ {g : G | ∀ P : E,(2^n:ℕ) • P=0 → pointMotion W g P=P})
    apply fibre.inter
    let T := {P : E // (2^n:ℕ) • P=0}
    convert isClosed_iInter (fun P : T ↦ fixedPoint_closed W P.val) using 1
    ext g
    exact ⟨fun h ↦ Set.mem_iInter.mpr (fun z ↦ h z.val z.property),fun h P hp ↦ Set.mem_iInter.mp h ⟨P,hp⟩⟩
  have nonempty (n : ℕ) : (D n).Nonempty := by
    obtain ⟨a,ha⟩ := onto (Multiplicative.ofAdd (b.toAdd/((24:ZMod p)^n)))
    refine ⟨a^(24^n),?_,?_⟩
    · rw [map_pow,ha]
      apply Multiplicative.toAdd.injective
      change (24^n:ℕ) • (b.toAdd/((24:ZMod p)^n))=b.toAdd
      rw [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_div_cancel₀ _ (pow_ne_zero _ t24)]
    · exact fun P hp ↦ pointMotion_pow W two a n P hp
  have anti {n m : ℕ} (hm : n≤m) : D m⊆D n := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
    intro g hg
    refine ⟨hg.1,fun P hp ↦ hg.2 P ?_⟩
    rw [pow_add,mul_comm,mul_smul,hp,smul_zero]
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed D
    (fun i j ↦ ⟨max i j,anti (le_max_left ..),anti (le_max_right ..)⟩) nonempty
    (fun n ↦ (closed n).isCompact) closed
  exact ⟨g,(Set.mem_iInter.mp hg 0).1,fun n ↦ (Set.mem_iInter.mp hg n).2⟩

end DimensionGrowth.EllipticArtinSchreier
