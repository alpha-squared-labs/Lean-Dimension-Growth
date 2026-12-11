/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiPatternFiltration
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleCurveStrata
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientEpimorphisms

/-! Constructing a selector from a specified family of polynomial tests.
The construction chooses no auxiliary open in its Boolean recursion. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Finset Topology
open scoped Classical ZeroObject
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections FourierConstructibleCurve
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {X : Scheme.{0}} {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "Sh" => Sheaf X.smallEtaleTopology (M)

/-- A prescribed finite list of opens suffices for the selector. The
criterion is evaluated on the tests outside the given stratum. -/
theorem selector_on_prescribed_tests {I : Type} [DecidableEq I] (V : I → X.Opens) (t : Finset I)
    (keep : Finset I → Prop) (A B : Sh ⥤ Sh) [A.Additive] [B.Additive] :
    ∃ L : Sh ⥤ Sh, L.Additive ∧ ∀ {Y : Scheme.{0}} (f : Y ⟶ X) (z : Finset I),
      (∀ y : Y, ∀ i ∈ t, (f y ∉ V i ↔ i ∈ z)) → ∀ F : Sh,
      Nonempty ((arithmeticPullback f (M)).obj (L.obj F) ≅
        (arithmeticPullback f (M)).obj (if keep (t ∩ z) then A.obj F else B.obj F)) := by
  classical
  induction t using Finset.induction_on generalizing keep with
  | empty =>
    by_cases h : keep ∅
    · exact ⟨A,inferInstance,fun f z _ F ↦ by simp [h]; exact ⟨Iso.refl _⟩⟩
    · exact ⟨B,inferInstance,fun f z _ F ↦ by simp [h]; exact ⟨Iso.refl _⟩⟩
  | insert i t fresh ih =>
    obtain ⟨inside,_,on⟩ := ih keep
    obtain ⟨outside,_,off⟩ := ih (fun s ↦ keep (insert i s))
    refine ⟨constructibleOpenFunctor (V i) inside outside,inferInstance,?_⟩
    intro Y f z tests F
    have tail (y : Y) (j) (hj : j ∈ t) := tests y j (mem_insert_of_mem hj)
    by_cases no : i ∈ z
    · have eq : insert i t ∩ z = insert i (t ∩ z) := by
        ext j
        by_cases e : j = i <;> simp_all
      rw [eq]
      exact ⟨constructibleOpenChoice_pullbackOutside (V i) _ _ f
        (fun y ↦ (tests y i (mem_insert_self ..)).mpr no) ≪≫ (off f z tail F).some⟩
    · have eq : insert i t ∩ z = t ∩ z := by
        ext j
        by_cases e : j = i <;> simp_all
      rw [eq]
      exact ⟨constructibleOpenChoice_pullbackInside (V i) _ _ f
        (fun y ↦ not_not.mp (fun out ↦ no ((tests y i (mem_insert_self ..)).mp out))) ≪≫ (on f z tail F).some⟩

/-- For a bounded affine support the Boolean part of the selector needs
at most b² principal opens of degree at most b. A separately marked open
is always retained on its entirety, as required by the phase model. -/
theorem boundedMarkedSelector {K : Type} [Field K] [IsAlgClosed K] {n b : ℕ}
    (S : Set (Vec K n)) (cx : complexity S b)
    (π : X ⟶ Spec (.of (fourierComponentRing S))) (O : X.Opens)
    (inside : (O : Set X) ⊆ π ⁻¹' fourierSchemeDomain S cx) :
    let Csh := Sheaf X.smallEtaleTopology (ModuleCat.{0} R)
    ∃ (t : Finset (Poly K n)) (zs : Finset (Finset (Poly K n))) (L : Csh ⥤ Csh),
      t.card ≤ b*b ∧ (∀ f ∈ t, f.totalDegree ≤ b) ∧ zs.card ≤ 2^(b*b) ∧
      (∀ x : X, π x ∈ fourierSchemeDomain S cx ↔ primePattern S t (π x) ∈ zs) ∧
      L.Additive ∧ FourierFiniteCut L ∧
      (∀ F, FourierConstructibleStalks (π ⁻¹' fourierSchemeDomain S cx) F (L.obj F)) ∧
      (∀ F, Nonempty ((arithmeticPullback O.ι (ModuleCat.{0} R)).obj (L.obj F) ≅
        (arithmeticPullback O.ι (ModuleCat.{0} R)).obj F)) ∧
      ∀ {Y : Scheme.{0}} (g : Y ⟶ X) (z : Finset (Poly K n)), z ⊆ t →
        (∀ y : Y, primePattern S t (π (g y)) = z) →
        ((∀ y : Y, g y ∈ O) ∨ (∀ y : Y, g y ∉ O)) → ∀ F,
          (z ∈ zs → Nonempty ((arithmeticPullback g (ModuleCat.{0} R)).obj (L.obj F) ≅
            (arithmeticPullback g (ModuleCat.{0} R)).obj F)) ∧
          (z ∉ zs → IsZero ((arithmeticPullback g (ModuleCat.{0} R)).obj (L.obj F))) := by
  classical
  intro Csh
  obtain ⟨t,zs,count,degree,sub,number,eq⟩ := boundedZeroPatterns cx
  let V (h : Poly K n) : X.Opens := π ⁻¹ᵁ PrimeSpectrum.basicOpen (Ideal.Quotient.mk (vanishingIdeal K S) h)
  have locus := primePattern_domain S t cx zs sub eq
  let Z := (0 : Csh ⥤ Csh)
  have zero (F : Csh) : IsZero (Z.obj F) := ((evaluation Csh Csh).obj F).map_isZero (isZero_zero _)
  obtain ⟨T,_,test⟩ := selector_on_prescribed_tests V t (· ∈ zs) (𝟭 Csh) Z
  let L := constructibleOpenFunctor O (𝟭 Csh) T
  have spec {Y : Scheme.{0}} (g : Y ⟶ X) (z : Finset (Poly K n)) (hz : z ⊆ t)
      (same : ∀ y : Y, primePattern S t (π (g y)) = z)
      (side : (∀ y : Y, g y ∈ O) ∨ (∀ y : Y, g y ∉ O)) (F : Csh) :
      (z ∈ zs → Nonempty ((arithmeticPullback g (M)).obj (L.obj F) ≅ (arithmeticPullback g (M)).obj F)) ∧
      (z ∉ zs → IsZero ((arithmeticPullback g (M)).obj (L.obj F))) := by
    have mem (y : Y) (i) (hi : i ∈ t) : g y ∉ V i ↔ i ∈ z := by
      rw [← same y,primePattern,Finset.mem_filter]
      exact ⟨fun h ↦ ⟨hi,not_not.mp h⟩, fun h ↦ not_not.mpr h.2⟩
    rcases side with on | off
    · refine ⟨fun _ ↦ ⟨constructibleOpenChoice_pullbackInside O _ _ g on⟩,fun rejected ↦ ?_⟩
      have no (y : Y) : False := by
        have h := inside (on y)
        rw [locus] at h
        change primePattern S t (π (g y)) ∈ zs at h
        exact rejected ((same y) ▸ h)
      apply EtaleLinearHom.geometricStalks_conservative.isZero_iff.mpr
      exact fun y ↦ (no y).elim
    · let e := constructibleOpenChoice_pullbackOutside O F (T.obj F) g off
      have w := test g z mem F
      rw [Finset.inter_eq_right.mpr hz] at w
      constructor
      · intro yes
        rw [ite_eq_left yes] at w
        exact ⟨e ≪≫ w.some⟩
      · intro no
        rw [ite_eq_right no] at w
        exact ((arithmeticPullback g (M)).map_isZero (zero F)).of_iso (e ≪≫ w.some)
  have finiteCut : FourierFiniteCut L := by
    refine ⟨insert O (t.image V),?_⟩
    intro Y g decided
    let z := t.filter fun i ↦ ∀ y : Y, g y ∉ V i
    have same (y : Y) : primePattern S t (π (g y)) = z := by
      ext i
      simp only [z,primePattern,Finset.mem_filter]
      refine and_congr_right fun hi ↦ ?_
      constructor
      · intro bad
        have out : g y ∉ V i := not_not.mpr bad
        exact (decided _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem V hi))).resolve_left (fun h ↦ out (h y))
      · exact fun h ↦ not_not.mp (h y)
    have h := spec g z (Finset.filter_subset ..) same (decided O (Finset.mem_insert_self ..))
    by_cases yes : z ∈ zs
    · exact .inl fun F ↦ (h F).1 yes
    · exact .inr fun F ↦ (h F).2 yes
  refine ⟨t,zs,L,count,degree,number,fun x ↦ by rw [locus]; rfl,inferInstance,finiteCut,?_,fun F ↦
    ⟨constructibleOpenChoice_restriction O F (T.obj F)⟩,fun g z hz h d F ↦ spec g z hz h d F⟩
  intro F Ω _ _ p
  let z := primePattern S t (π (p default))
  have hz : z ⊆ t := Finset.filter_subset ..
  have same (y : Spec (.of Ω)) : primePattern S t (π (p y)) = z := congrArg (fun w ↦ primePattern S t (π (p w))) (Subsingleton.elim y default)
  have side : (∀ y, p y ∈ O) ∨ (∀ y, p y ∉ O) := by
    by_cases h : p default ∈ O
    · exact .inl fun y ↦ (Subsingleton.elim y default) ▸ h
    · exact .inr fun y ↦ (Subsingleton.elim y default) ▸ h
  let st := (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).sheafFiber (A := M)
  let c (G : Csh) : st.obj ((arithmeticPullback p (M)).obj G) ≅ (Scheme.pointSmallEtale p).sheafFiber.obj G :=
    (arithmeticPullbackStalk p (M) (𝟙 _)).app G ≪≫ eqToIso (by simp)
  have equiv : p default ∈ π ⁻¹' fourierSchemeDomain S cx ↔ z ∈ zs := by rw [locus]; rfl
  have h := spec p z hz same side F
  exact ⟨fun yes ↦ ⟨(c _).symm ≪≫ st.mapIso (h.1 (equiv.mp yes)).some ≪≫ c F⟩,
    fun no ↦ (st.map_isZero (h.2 (fun yes ↦ no (equiv.mpr yes)))).of_iso (c _).symm⟩

/-- One functor works for every supplied complexity bound for this
support. In particular its choice precedes the use of any particular
bound in the Betti estimate. -/
theorem uniformMarkedSelector {K : Type} [Field K] [IsAlgClosed K] {n : ℕ} (S : Set (Vec K n))
    (π : X ⟶ Spec (.of (fourierComponentRing S))) (T : Set X) (cons : IsConstructible T)
    (comp : ∀ b (cx : complexity S b), T = π ⁻¹' fourierSchemeDomain S cx)
    (O : X.Opens) (inside : (O : Set X) ⊆ T) :
    ∃ L : Sh ⥤ Sh, L.Additive ∧ FourierFiniteCut L ∧
      (∀ F, FourierConstructibleStalks T F (L.obj F) ∧ Nonempty ((arithmeticPullback O.ι (M)).obj (L.obj F) ≅
        (arithmeticPullback O.ι (M)).obj F)) ∧
      ∀ b, complexity S b → ∃ (t : Finset (Poly K n)) (zs : Finset (Finset (Poly K n))),
        t.card ≤ b*b ∧ (∀ f ∈ t, f.totalDegree ≤ b) ∧ zs.card ≤ 2^(b*b) ∧
        (∀ x : X, x ∈ T ↔ primePattern S t (π x) ∈ zs) ∧
        ∀ {Y : Scheme.{0}} (g : Y ⟶ X) (z : Finset (Poly K n)), z ⊆ t →
          (∀ y : Y, primePattern S t (π (g y)) = z) →
          ((∀ y : Y, g y ∈ O) ∨ (∀ y : Y, g y ∉ O)) → ∀ F,
            (z ∈ zs → Nonempty ((arithmeticPullback g (M)).obj (L.obj F) ≅ (arithmeticPullback g (M)).obj F)) ∧
            (z ∉ zs → IsZero ((arithmeticPullback g (M)).obj (L.obj F))) := by
  classical
  by_cases bounded : ∃ b, complexity S b
  · let m := Nat.find bounded
    have cm : complexity S m := Nat.find_spec bounded
    obtain ⟨t,zs,L,count,degree,number,mem,add,finite,stalk,mark,test⟩ :=
      boundedMarkedSelector (R := R) S cm π O ((comp m cm) ▸ inside)
    refine ⟨L,add,finite,fun F ↦ ⟨(comp m cm) ▸ stalk F,mark F⟩,?_⟩
    intro b cb
    have le : m ≤ b := Nat.find_min' bounded cb
    have sq := Nat.mul_le_mul le le
    exact ⟨t,zs,count.trans sq,fun f hf ↦ (degree f hf).trans le,
      number.trans (Nat.pow_le_pow_right (by decide) sq),fun x ↦ (comp m cm) ▸ mem x,@test⟩
  · obtain ⟨L,add,finite,stalk⟩ := fourierConstructibleFunctor_stratified (R := R) cons O inside
    exact ⟨L,add,finite,stalk,fun b cb ↦ (bounded ⟨b,cb⟩).elim⟩

end DimensionGrowth.BettiPhaseGraph
