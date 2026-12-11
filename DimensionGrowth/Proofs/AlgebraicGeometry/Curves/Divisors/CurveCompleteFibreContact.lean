/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.CurveParameterFibrePoints
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.CurveBoundedContactFamily
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.CurveFiniteEtaleParameterChart

/-! Complete parameter fibres furnish all the simple, doubled, and
auxiliary markings in the bounded contact construction. -/

@[expose] public noncomputable section
open Polynomial AlgebraicGeometry DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.CurveInterpolation

attribute [local instance] RingHom.ker_isPrime

variable {k R : Type} [Field k] [IsAlgClosed k] [NeZero (2 : k)] [CommRing R] [IsDedekindDomain R]
  [Algebra k R] [Algebra k[X] R] [IsScalarTower k k[X] R] [Module.Finite k[X] R] [Module.IsTorsionFree k[X] R]

abbrev localizedParameterChart (R : Type) [CommRing R] [Algebra k[X] R] (f : k[X]) :=
  Localization.Away (algebraMap k[X] R f)

/-- All moving and auxiliary marks for complete parameter fibres,
together with the global numerator and its local bounds. -/
def CompleteFibreContact (f : k[X]) (s : Finset k) {c : k} (o : (rationalParameterIdeal c).primesOver R)
    {F Γ ν : Type} [Field F] [Algebra k F] [LinearOrderedCommGroupWithZero Γ]
    (e : R →ₐ[k] F) (v : ν → Valuation F Γ) : Prop :=
    let A := localizedParameterChart R f
    let den := algebraMap k[X] R ((X - C c) * (s.prod fun u ↦ X - C u) ^ 2)
    ∃ (x₀ : A →ₐ[k] k) (V : (Spec (.of A)).Opens),
      (∀ r, x₀ (algebraMap R A r) = parameterFibrePoint o r) ∧
      Spec.map (CommRingCat.ofHom x₀.toRingHom) (IsLocalRing.closedPoint k) ∈ V ∧
      ∀ x : A →ₐ[k] k, Spec.map (CommRingCat.ofHom x.toRingHom) (IsLocalRing.closedPoint k) ∈ V →
        ∃ (y : fullFibreMarks R s → A →ₐ[k] k) (g : R),
          let q (i : Option (fullFibreMarks R s)) := RingHom.ker (Option.elim' x y i)
          Function.Injective q ∧
          (∀ i (p : (rationalParameterIdeal c).primesOver R), p ≠ o →
            (Option.elim' x y i).comp (IsScalarTower.toAlgHom k R A) ≠ parameterFibrePoint p) ∧ g ≠ 0 ∧
          (∀ p : (rationalParameterIdeal c).primesOver R, p ≠ o → parameterFibrePoint p g = 0) ∧
          (∀ j, v j (e g / e den) ≤ 1) ∧
          1 ≤ Ring.ord (Localization.AtPrime (q none)) (algebraMap A _ (algebraMap R A g)) ∧
          ∀ i, 2 ≤ Ring.ord (Localization.AtPrime (q (some i))) (algebraMap A _ (algebraMap R A g))

/-- With a specified nonempty set of completely reduced parameter fibres
and one further fibre, choose every doubled branch, one simple branch,
and all other branches of the simple fibre simultaneously. Bounded
interpolation then produces a nonempty open of actual sections. -/
theorem exists_completeFibre_contact (f : k[X]) (hf : f ≠ 0)
    [Algebra.Etale k[X] (localizedParameterChart R f)] (s : Finset k) (hs : s.Nonempty) (c : k)
    (apart : c ∉ s) (safe : ∀ u, u = c ∨ u ∈ s → eval u f ≠ 0)
    (o : (rationalParameterIdeal c).primesOver R)
    {F Γ ν : Type} [Field F] [Algebra k F] [LinearOrderedCommGroupWithZero Γ]
    (e : R →ₐ[k] F) (v : ν → Valuation F Γ) [∀ j, (v j).IsTrivialOn k]
    (interp : let h := s.prod fun u ↦ X - C u
      let a := algebraMap k[X] R (X - C c)
      let b := algebraMap k[X] R h
      ∀ {J : Type} [Finite J] (z : J → R →ₐ[k] k), Function.Injective z →
        (∀ i, z i (a * b) = 0) → ∀ vals : J → k, ∃ g : R,
          (∀ i, z i g = vals i) ∧ ∀ j, v j (e g / e (a * b ^ 2)) ≤ 1) :
    CompleteFibreContact f s o e v := by
  classical
  let A := localizedParameterChart R f
  let h := s.prod fun u ↦ X - C u
  let a := algebraMap k[X] R (X - C c)
  let b := algebraMap k[X] R h
  let r := IsScalarTower.toAlgHom k R A
  let I := fullFibreMarks R s
  let J := {q : (rationalParameterIdeal c).primesOver R // q ≠ o}
  have finite (u : k) : Finite ((rationalParameterIdeal u).primesOver R) :=
    (Algebra.QuasiFinite.finite_primesOver (S := R) _).to_subtype
  let : Fintype I := Fintype.ofFinite I
  have : Nonempty I := by
    obtain ⟨u,hu⟩ := hs
    exact ⟨⟨⟨u,hu⟩,Classical.choice (inferInstance : Nonempty ((rationalParameterIdeal u).primesOver R))⟩⟩
  have goodf : algebraMap k[X] R f ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective k[X] R)).mpr hf
  have : IsDomain A := IsLocalization.Away.isDomain A goodf
  have : IsDedekindDomain A := IsLocalization.isDedekindDomain R (powers_le_nonZeroDivisors_of_noZeroDivisors goodf) A
  obtain ⟨x,hx⟩ := exists_parameterFibrePoint_lift o f (safe c (Or.inl rfl))
  choose y hy using fun i : I ↦ exists_parameterFibrePoint_lift i.2 f (safe _ (Or.inr i.1.property))
  let aux (j : J) := parameterFibrePoint j.val
  let z (j : Option I ⊕ J) := parameterFibrePoint (allParameterFibreMark s o j).2
  have inj : Function.Injective z := parameterFibrePoint_injective.comp (allParameterFibreMark_injective s apart o)
  have ev (i : Option I ⊕ J) : Sum.elim (fun l ↦ (Option.elim' x y l).comp r) aux i = z i := by
    cases i with
    | inl l => cases l with
      | none => exact AlgHom.ext hx
      | some u => exact AlgHom.ext (hy u)
    | inr u => rfl
  have simple : x (r a) = 0 := by
    change x (algebraMap R A (algebraMap k[X] R (X - C c))) = 0
    rw [hx,parameterFibrePoint_polynomial]; simp
  have double (i : I) : y i (r b) = 0 := by
    change y i (algebraMap R A (algebraMap k[X] R h)) = 0
    rw [hy,parameterFibrePoint_polynomial]
    exact (finiteParameterProduct_simple s i.1.property).1
  have away (i : I) : y i (r a) ≠ 0 := by
    change y i (algebraMap R A (algebraMap k[X] R (X - C c))) ≠ 0
    rw [hy,parameterFibrePoint_polynomial]
    simp only [eval_sub,eval_X,eval_C,sub_ne_zero]
    exact fun eq ↦ apart (eq ▸ i.1.property)
  have trans (i : I) : y i (etaleParameterDerivative (k := k) (r b)) ≠ 0 := by
    change y i (etaleParameterDerivative (k := k) (algebraMap R A (algebraMap k[X] R h))) ≠ 0
    rw [← IsScalarTower.algebraMap_apply,etaleParameterDerivative_algebraMap,
      IsScalarTower.algebraMap_apply k[X] R A,hy,parameterFibrePoint_polynomial]
    exact (finiteParameterProduct_simple s i.1.property).2
  have auxzero (j : J) : aux j a = 0 := by
    change parameterFibrePoint j.val (algebraMap k[X] R (X - C c)) = 0
    rw [parameterFibrePoint_polynomial]; simp
  have kills (i : Option I ⊕ J) : z i (a * b) = 0 := by
    rw [← ev]
    cases i with
    | inl l => cases l with
      | none => change x (r (a * b)) = 0; rw [map_mul,map_mul,simple,zero_mul]
      | some j => change y j (r (a * b)) = 0; rw [map_mul,map_mul,double,mul_zero]
    | inr j => simp [auxzero]
  have complete := exists_open_bounded_contact_family_away r e v a b x y aux simple double away trans
    (fun j ↦ by simp [auxzero]) (fun vals ↦ by
      obtain ⟨g,hg,hbound⟩ := interp z inj kills vals
      exact ⟨g,fun i ↦ (congrArg (fun z' : R →ₐ[k] k ↦ z' g) (ev i)).trans (hg i),hbound⟩)
  obtain ⟨V,ho,Vpts⟩ := complete
  refine ⟨x,V,hx,ho,fun x' hx' ↦ ?_⟩
  obtain ⟨y',g,disjoint,distinct,nonzero,extra,infty,one,two⟩ := Vpts x' hx'
  refine ⟨y',g,distinct,fun i p hp ↦ disjoint i ⟨p,hp⟩,nonzero,fun q hq ↦ extra ⟨q,hq⟩,?_,one,two⟩
  simpa only [map_mul,map_pow] using infty

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

/-- Every finite torsion-free Dedekind parameter algebra with separable
fraction-field extension admits the complete moving-contact construction.
The number of entire doubled fibres can be made arbitrarily large, and
the bounds at the finite set of infinite places hold simultaneously. -/
theorem exists_completeFibre_contact_of_separable [Algebra.IsSeparable (FractionRing k[X]) (FractionRing R)]
    {F Γ ν : Type} [Field F] [Algebra k F] [LinearOrderedCommGroupWithZero Γ]
    [MulArchimedean Γ] [Finite ν] (e : R →ₐ[k] F) (t : F)
    (base : ∀ p : k[X], e (algebraMap k[X] R p) = p.aeval t)
    (v : ν → Valuation F Γ) [∀ j, (v j).IsTrivialOn k] (pole : ∀ j, 1 < v j t) (n : ℕ) :
    ∃ f : k[X], f ≠ 0 ∧ Algebra.Etale k[X] (localizedParameterChart R f) ∧
      ∃ (s : Finset k) (c : k), c ∉ s ∧ n ≤ s.card ∧
        (∀ u, u = c ∨ u ∈ s → ∀ q : (rationalParameterIdeal u).primesOver R,
          (Ring.ord (Localization.AtPrime q.val) (algebraMap k[X] _ (X - C u))).toNat = 1) ∧
        ∃ o : (rationalParameterIdeal c).primesOver R, CompleteFibreContact f s o e v := by
  classical
  obtain ⟨f,hf,chart⟩ := exists_finite_etale_parameter_chart (R := k[X]) (A := R)
  obtain ⟨s,c,apart,card,avoid,reduced,interp⟩ := exists_doubleContact_interpolation_fibres_away
    R e.toRingHom t base v pole (max n 1) f.roots.toFinset
  have safe (u : k) (hu : u = c ∨ u ∈ s) : eval u f ≠ 0 := fun zero ↦ avoid u hu
    (Multiset.mem_toFinset.mpr ((mem_roots hf).mpr zero))
  let o : (rationalParameterIdeal c).primesOver R := Classical.choice inferInstance
  refine ⟨f,hf,chart,s,c,apart,(le_max_left _ _).trans card,reduced,o,?_⟩
  apply exists_completeFibre_contact f hf s (Finset.card_pos.mp ((le_max_right _ _).trans card)) c apart safe o e v
  let h := s.prod fun u ↦ X - C u
  let a := algebraMap k[X] R (X - C c)
  let b := algebraMap k[X] R h
  dsimp only
  intro J _ z inj killed vals
  obtain ⟨g,hg,regular⟩ := interp z inj (fun i ↦ (congrArg (z i) (map_mul (algebraMap k[X] R) _ _)).trans (killed i)) vals
  have den : e (a * b ^ 2) = ((X - C c) * h).aeval t * h.aeval t := by
    simp only [a,b,map_mul,map_pow,base]
    ring
  exact ⟨g,hg,fun j ↦ den.symm ▸ regular j⟩

end DimensionGrowth.CurveInterpolation
