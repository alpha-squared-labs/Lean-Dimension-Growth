/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.EtaleCurveFirstKummer
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierOrdinaryDivisor

/-! The two-torsion in the étale Picard group of a proper smooth geometric
curve is exactly the subgroup of function-field square classes with even divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections
namespace DivisorPowerClasses

variable {A D : Type*} [AddCommGroup A] [AddCommGroup D] (p : A →+ D) (n : ℕ)
local notation "nA" => nsmulAddMonoidHom (α := A) n
local notation "nD" => nsmulAddMonoidHom (α := D) n

/-- A rational function and a divisor whose multiple is its principal divisor. -/
def rootPairs : AddSubgroup (A × D) where
  carrier := {x | p x.1 = n • x.2}
  zero_mem' := by simp
  add_mem' {x y} hx hy := (map_add p _ _).trans ((congrArg₂ (· + ·) hx hy).trans (nsmul_add _ _ _).symm)
  neg_mem' {x} hx := by
    change p (-x.1) = n • (-x.2)
    rw [map_neg,hx,smul_neg]

def functionClass : rootPairs p n →+ A ⧸ (nA).range :=
  (QuotientAddGroup.mk' (nA).range).comp ((AddMonoidHom.fst A D).comp (rootPairs p n).subtype)

def divisorClass : rootPairs p n →+ D ⧸ p.range :=
  (QuotientAddGroup.mk' p.range).comp ((AddMonoidHom.snd A D).comp (rootPairs p n).subtype)

/-- A specific function represents an unramified class precisely when its divisor
has an ordinary n-th part, independently of how the function class was represented. -/
theorem mk_mem_functionClass_iff (a : A) :
    QuotientAddGroup.mk' (nA).range a ∈ (functionClass p n).range ↔ ∃ d, p a = n • d := by
  constructor
  · rintro ⟨x,hx⟩
    change QuotientAddGroup.mk' (nA).range x.val.1 = QuotientAddGroup.mk' (nA).range a at hx
    obtain ⟨b,hb⟩ := (QuotientAddGroup.eq_zero_iff (a - x.val.1)).mp (by
      change QuotientAddGroup.mk' (nA).range (a-x.val.1) = 0
      rw [map_sub,hx,sub_self])
    change n • b = a - x.val.1 at hb
    have eq := (eq_sub_iff_add_eq.mp hb).symm
    exact ⟨p b+x.val.2, by rw [eq,map_add,map_nsmul,x.property,nsmul_add]⟩
  · rintro ⟨d,hd⟩
    exact ⟨⟨(a,d),hd⟩,rfl⟩

/-- The image consists of all classes killed by multiplication by n. -/
theorem divisorClass_range :
    (divisorClass p n).range = (nsmulAddMonoidHom (α := D ⧸ p.range) n).ker := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    change n • QuotientAddGroup.mk' p.range x.val.2 = 0
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨x.val.1,x.property⟩
  · induction z using QuotientAddGroup.induction_on with
    | _ d =>
      intro hd
      change n • QuotientAddGroup.mk' p.range d = 0 at hd
      rw [← map_nsmul] at hd
      obtain ⟨a,ha⟩ := (QuotientAddGroup.eq_zero_iff _).mp hd
      exact ⟨⟨(a,d),ha⟩,rfl⟩

/-- If the divisor group has no n-torsion and constants have n-th roots,
the function and divisor classes on the same pairs have identical kernels. -/
theorem kernel_eq (torsionfree : Function.Injective (nD))
    (constants : ∀ a, p a = 0 → ∃ b, n • b = a) :
    (divisorClass p n).ker = (functionClass p n).ker := by
  ext x
  constructor
  · intro hx
    change QuotientAddGroup.mk' p.range x.val.2 = 0 at hx
    obtain ⟨b,hb⟩ := (QuotientAddGroup.eq_zero_iff _).mp hx
    obtain ⟨c,hc⟩ := constants (x.val.1 - n • b) (by rw [map_sub,map_nsmul,hb,x.property,sub_self])
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact ⟨c+b, by change n • (c+b) = x.val.1; rw [nsmul_add,hc,sub_add_cancel]⟩
  · intro hx
    change QuotientAddGroup.mk' (nA).range x.val.1 = 0 at hx
    obtain ⟨b,hb⟩ := (QuotientAddGroup.eq_zero_iff _).mp hx
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    refine ⟨b,torsionfree ?_⟩
    change n • p b = n • x.val.2
    exact (map_nsmul p n b).symm.trans ((congrArg p hb).trans x.property)

/-- Send an n-torsion divisor class [D] to the class of any f with div(f)=nD. -/
def torsionEquiv (torsionfree : Function.Injective (nD))
    (constants : ∀ a, p a = 0 → ∃ b, n • b = a) :
    (nsmulAddMonoidHom (α := D ⧸ p.range) n).ker ≃+ (functionClass p n).range :=
  (AddEquiv.addSubgroupCongr (divisorClass_range p n).symm).trans
    ((QuotientAddGroup.quotientKerEquivRange (divisorClass p n)).symm.trans
      ((QuotientAddGroup.quotientAddEquivOfEq (kernel_eq p n torsionfree constants)).trans
        (QuotientAddGroup.quotientKerEquivRange (functionClass p n))))

/-- A group isomorphism restricts to the kernels of multiplication. -/
def torsionCongr (e : A ≃+ D) :
    (nA).ker ≃+ (nD).ker where
  toFun x := ⟨e x.val,(map_nsmul e n x.val).symm.trans ((congrArg e x.property).trans (map_zero e))⟩
  invFun x := ⟨e.symm x.val,(map_nsmul e.symm n x.val).symm.trans ((congrArg e.symm x.property).trans (map_zero e.symm))⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)

end DivisorPowerClasses

variable {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C]
  (f : C ⟶ Spec (.of k)) [IsProper f] [SmoothOfRelativeDimension 1 f] (dim : topologicalKrullDim C = 1)
local notation "p" => ordinaryClosedPrincipalDivisor C dim
local notation "E" => etaleCartierSequence C

include f in
/-- A rational function with trivial divisor on a proper geometric curve admits every
positive integral root among rational functions, because it is a global unit. -/
theorem zeroDivisor_hasRoot (n : ℕ) (pos : 0 < n) (a : Additive C.functionFieldˣ) (ha : (p) a = 0) :
    ∃ b, n • b = a := by
  have zero : principalEtaleCartierDivisor C a = 0 := (smoothCurveCartierWeilEquiv f dim).injective
    ((smoothCurveCartierWeilEquiv_principalDivisor f dim a).trans (ha.trans (map_zero _).symm))
  change Sheaf.H.map (E).g 0 ((globalGenericUnits C).symm a) = 0 at zero
  obtain ⟨v,hv⟩ := Sheaf.H.longSequence_exact₂ (etaleCartierSequence_shortExact C) _ zero
  let e := properEtaleGlobalUnits C f
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq ((e v).toMul : k) pos
  have nz : r ≠ 0 := by
    rintro rfl
    exact (e v).toMul.ne_zero (by simpa [zero_pow pos.ne'] using hr.symm)
  let U := e.symm (Additive.ofMul (Units.mk0 r nz))
  have eq : n • U = v := by
    apply e.injective
    rw [map_nsmul,e.apply_symm_apply]
    exact congrArg Additive.ofMul (Units.ext hr)
  let t := (globalGenericUnits C).toAddMonoidHom.comp (Sheaf.H.map (E).f 0)
  refine ⟨t U,?_⟩
  exact (map_nsmul t n U).symm.trans ((congrArg t eq).trans <|
    (congrArg (globalGenericUnits C) hv).trans ((globalGenericUnits C).apply_symm_apply _))

/-- The square classes represented by rational functions whose order at every
closed point is even. The class records the function modulo ordinary squares. -/
abbrev unramifiedPowerClasses (n : ℕ) := (DivisorPowerClasses.functionClass (p) n).range

theorem mem_unramifiedPowerClasses_iff (n : ℕ) (a : Additive C.functionFieldˣ) :
    QuotientAddGroup.mk' (nsmulAddMonoidHom (α := Additive C.functionFieldˣ) n).range a ∈
      unramifiedPowerClasses dim n ↔ ∀ x : closedPoints C, (n : ℤ) ∣ C.ord a.toMul.val x.val := by
  rw [DivisorPowerClasses.mk_mem_functionClass_iff]
  constructor
  · rintro ⟨d,hd⟩ x
    rw [← ordinaryClosedPrincipalDivisor_coeff C dim a x,hd,WeilDivisor.coeff_nsmul]
    exact ⟨d.coeff x,nsmul_eq_mul ..⟩
  · intro divisibility
    let d := Finsupp.mapRange (fun t : ℤ ↦ t / (n : ℤ)) (by simp) ((p) a)
    refine ⟨d, WeilDivisor.ext fun x ↦ ?_⟩
    rw [WeilDivisor.coeff_nsmul]
    change ((p) a).coeff x = (n : ℤ) * (((p) a).coeff x / (n : ℤ))
    rw [ordinaryClosedPrincipalDivisor_coeff]
    exact (Int.mul_ediv_cancel' (divisibility x)).symm

/-- Picard n-torsion as unramified function-field power classes, for every positive n. -/
def smoothProperPicardPowerClasses (n : ℕ) (pos : 0 < n) :
    (nsmulAddMonoidHom (α := Sheaf.H.{0} (etaleUnits C) 1) n).ker ≃+ unramifiedPowerClasses dim n := by
  apply (DivisorPowerClasses.torsionCongr n (smoothCurveWeilClassEtalePicard f dim).symm).trans
  apply DivisorPowerClasses.torsionEquiv
  · intro d t eq
    ext x
    have hx := congrArg (fun a : WeilDivisor (closedPoints C) ↦ a x) eq
    change (n • d) x = (n • t) x at hx
    change d x = t x
    simpa [Finsupp.smul_apply, nsmul_eq_mul, pos.ne'] using hx
  · exact zeroDivisor_hasRoot f dim n pos

end DimensionGrowth.EtaleCompactSections
