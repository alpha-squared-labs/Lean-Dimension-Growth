/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneGeometricCompactFiniteness
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneLisseCompactZero
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneCoefficientReductions
import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilArithmeticModTwo
import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientEpimorphisms

/-! Exact coefficient reductions on geometric first compact cohomology. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale Opposite
open Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Extension
variable {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (R : Type) [CommRing R]
local instance : (extensionByZero j R).Additive := (extensionByZeroAdjunction j).left_adjoint_additive

/-- Exactness of extension by zero in the small module universe, checked on
interior stalks and on the zero stalks outside the open. -/
theorem smallExtensionByZero_shortExact (S : ShortComplex (Sheaf U.smallEtaleTopology (ModuleCat.{0} R)))
    (h : S.ShortExact) : (S.map (extensionByZero j R)).ShortExact := by
  apply (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms
    (ModuleCat.{0} R)).shortExact_iff _).mpr
  rintro ⟨_,⟨x⟩⟩
  let s := geometricPoint x
  change ((S.map (extensionByZero j R)).map (Scheme.pointSmallEtale s).sheafFiber).ShortExact
  by_cases inside : s default ∈ Set.range j
  · rw [← liftPointToOpen_fac j s inside]
    exact ShortComplex.shortExact_of_iso (S.mapNatIso (extensionByZero_interiorStalk j
      (R := R) (liftPointToOpen j s inside))).symm (h.map_of_exact _)
  · exact {
      exact := ShortComplex.exact_of_isZero_X₂ _ (extensionByZero_geometricBoundary j S.X₂ s inside)
      mono_f := (extensionByZero_geometricBoundary j S.X₁ s inside).mono _
      epi_g := (extensionByZero_geometricBoundary j S.X₃ s inside).epi _ }
end Extension

variable {k : Type} [Field k] (Ω : Type) [Field Ω] [Algebra k Ω] {X : Scheme.{0}}
  (f : X ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f)) (ℓ : ℕ) [Fact ℓ.Prime]
  (S : ℕᵒᵖ ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{0} ℤ_[ℓ]))
local notation "D" n:arg => smallGeometricCompactDiagram Ω f j ℓ n S
local notation "H" n:arg => extensionByZero j.immersion ℤ_[ℓ] ⋙ realizedLinearFunctor ℤ_[ℓ]
  (arithmeticPullback (fieldBaseChangeProj (Over.mk j.toBase) Ω) AddCommGrpCat.{0} ⋙
    Sheaf.functorH.{0,0} (fieldBaseChange (Over.mk j.toBase) Ω).smallEtaleTopology n)

/-- Vanishing in the preceding degree makes the coefficient inclusion on
geometric compact cohomology injective. -/
private theorem compactLevel_inclusion_injective (d n : ℕ) (zero : IsZero ((D d).obj (op 0)))
    (incl : S.obj (op n) ⟶ S.obj (op (n+1)))
    (z : incl ≫ S.map (homOfLE (Nat.zero_le (n+1))).op = 0)
    (ses : (ShortComplex.mk incl _ z).ShortExact) :
    Function.Injective ((H (d+1)).map incl) := by
  let E := extensionByZero j.immersion ℤ_[ℓ]
  have : E.Additive := (extensionByZeroAdjunction j.immersion).left_adjoint_additive
  have h := arithmeticPullback_shortExact
    (fieldBaseChangeProj (Over.mk j.toBase) Ω) _ (EtaleLinearHom.shortExact_underlyingAbelian _
      (smallExtensionByZero_shortExact j.immersion ℤ_[ℓ] _ ses))
  apply (injective_iff_map_eq_zero ((H (d+1)).map incl).hom).mpr
  intro a ha
  obtain ⟨b,hb⟩ := Sheaf.H.longSequence_exact₁ h a ha (n₀ := d) rfl
  have trivial := (ModuleCat.isZero_iff_subsingleton.mp zero).elim b 0
  exact hb.symm.trans ((congrArg (Sheaf.H.δ h d (d+1) rfl) trivial).trans (map_zero _))

/-- Vanishing modulo ℓ in degree d excludes ℓ-torsion in integral
geometric compact cohomology in degree d+1. -/
theorem geometricCompactIntegral_regular_of_prev_zero (d : ℕ) (red : HasFirstCoefficientReductions ℓ S)
    (zero : IsZero ((D d).obj (op 0))) (x : ↑(limit (D (d+1)))) (hx : ℓ • x = 0) : x = 0 := by
  let E := extensionByZero j.immersion ℤ_[ℓ]
  have : E.Additive := (extensionByZeroAdjunction j.immersion).left_adjoint_additive
  apply Concrete.limit_ext (D (d+1))
  intro i
  let n := i.unop
  obtain ⟨incl, ur, _, z, ses⟩ := red n
  have inj := compactLevel_inclusion_injective Ω f j ℓ S d n zero incl z ses
  rw [map_zero]
  apply inj
  rw [map_zero]
  let t := (homOfLE n.le_succ).op
  have w := ConcreteCategory.congr_hom (limit.w (D (d+1)) t) x
  change (H (d+1)).map incl (limit.π (D (d+1)) (op n) x) = 0
  rw [← w]
  have h : (D (d+1)).map t ≫ (H (d+1)).map incl = ℓ • 𝟙 _ :=
    (Functor.map_comp (H (d+1)) _ _).symm.trans (((H (d+1)).congr_map ur).trans (by simp))
  calc
    _ = ℓ • limit.π (D (d+1)) (op (n+1)) x := ConcreteCategory.congr_hom h _
    _ = 0 := by rw [← map_nsmul, hx, map_zero]

/-- The kernel of reduction on integral compact cohomology in degree d+1
consists of ℓ-multiples when the preceding residue cohomology vanishes. -/
theorem geometricCompact_divide_of_coefficientSequences (d : ℕ)
    (zero : IsZero ((D d).obj (op 0)))
    (incl : ∀ n : ℕ, S.obj (op n) ⟶ S.obj (op (n+1)))
    (ur : ∀ n, S.map (homOfLE n.le_succ).op ≫ incl n = ℓ • 𝟙 _)
    (ru : ∀ n, incl n ≫ S.map (homOfLE n.le_succ).op = ℓ • 𝟙 _)
    (z : ∀ n, incl n ≫ S.map (homOfLE (Nat.zero_le (n+1))).op = 0)
    (ses : ∀ n, (ShortComplex.mk (incl n) _ (z n)).ShortExact)
    (x : ↑(limit (D (d+1)))) (hx : limit.π (D (d+1)) (op 0) x = 0) :
    ∃ y : ↑(limit (D (d+1))), ℓ • y = x := by
  let E := extensionByZero j.immersion ℤ_[ℓ]
  have : E.Additive := (extensionByZeroAdjunction j.immersion).left_adjoint_additive
  have h (n : ℕ) := arithmeticPullback_shortExact
    (fieldBaseChangeProj (Over.mk j.toBase) Ω) _ (EtaleLinearHom.shortExact_underlyingAbelian _
      (smallExtensionByZero_shortExact j.immersion ℤ_[ℓ] _ (ses n)))
  apply adicTower_divide_of_levelInclusions ℓ (D (d+1)) (fun n ↦ (H (d+1)).map (incl n)) _ _ _ _ x hx
  · exact fun n ↦ compactLevel_inclusion_injective Ω f j ℓ S d n zero (incl n) (z n) (ses n)
  · intro n
    exact (Functor.map_comp (H (d+1)) _ _).symm.trans (((H (d+1)).congr_map (ur n)).trans (by simp))
  · intro n
    exact (Functor.map_comp (H (d+1)) _ _).symm.trans (((H (d+1)).congr_map (ru n)).trans (by simp))
  · intro n y hy
    exact ((ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₂' (h n) (d+1)) y).mp hy

/-- From short exact coefficient sequences 0 → Sₙ → Sₙ₊₁ → S₀ → 0 and compact H⁰(S₀)=0,
one obtains actual division by ℓ in the reduction kernel of the integral H¹ limit. -/
theorem geometricCompactFirst_divide_of_coefficientSequences
    (zero : IsZero ((D 0).obj (op 0)))
    (incl : ∀ n : ℕ, S.obj (op n) ⟶ S.obj (op (n+1)))
    (ur : ∀ n, S.map (homOfLE n.le_succ).op ≫ incl n = ℓ • 𝟙 _)
    (ru : ∀ n, incl n ≫ S.map (homOfLE n.le_succ).op = ℓ • 𝟙 _)
    (z : ∀ n, incl n ≫ S.map (homOfLE (Nat.zero_le (n+1))).op = 0)
    (ses : ∀ n, (ShortComplex.mk (incl n) _ (z n)).ShortExact)
    (x : ↑(limit (D 1))) (hx : limit.π (D 1) (op 0) x = 0) :
    ∃ y : ↑(limit (D 1)), ℓ • y = x :=
  geometricCompact_divide_of_coefficientSequences Ω f j ℓ S 0 zero incl ur ru z ses x hx

/-- Exact coefficient reductions propagate the annihilator of the residue
cohomology to the corresponding power of ℓ at each precision. -/
private theorem compactLevel_annihilator_of_reductions (d : ℕ) (red : HasFirstCoefficientReductions ℓ S)
    (ann : ∀ x : (D d).obj (op 0), ℓ • x = 0) (n : ℕ) (x : (D d).obj (op n)) :
    ℓ ^ (n+1) • x = 0 := by
  let E := extensionByZero j.immersion ℤ_[ℓ]
  have : E.Additive := (extensionByZeroAdjunction j.immersion).left_adjoint_additive
  induction n with
  | zero => simpa using ann x
  | succ n ih =>
    obtain ⟨incl,ur,_,_,_⟩ := red n
    let t := (homOfLE n.le_succ).op
    have h : (D d).map t ≫ (H d).map incl = ℓ • 𝟙 _ :=
      (Functor.map_comp (H d) _ _).symm.trans (((H d).congr_map ur).trans (by simp))
    have e : (H d).map incl ((D d).map t x) = ℓ • x := ConcreteCategory.congr_hom h x
    rw [pow_succ, mul_smul, ← e]
    exact (map_nsmul ((H d).map incl).hom (ℓ ^ (n+1)) ((D d).map t x)).symm.trans
      ((congrArg ((H d).map incl) (ih ((D d).map t x))).trans (map_zero _))

/-- For a tower with exact reductions, preceding residue vanishing and finite
residue cohomology killed by ℓ give finite generation in the next degree. -/
theorem geometricCompactIntegral_finite_of_prev_zero (d : ℕ) (red : HasFirstCoefficientReductions ℓ S)
    (zero : IsZero ((D d).obj (op 0))) [Finite ((D (d+1)).obj (op 0))]
    (ann : ∀ x : (D (d+1)).obj (op 0), ℓ • x = 0) :
    Module.Finite ℤ_[ℓ] ↑(limit (D (d+1))) := by
  have seq := red
  unfold HasFirstCoefficientReductions at seq
  choose incl ur ru z ses using seq
  apply adicTower_finite_of_firstReduction ℓ (D (d+1))
  · exact fun i ↦ compactLevel_annihilator_of_reductions Ω f j ℓ S (d+1) red ann i.unop
  · exact geometricCompact_divide_of_coefficientSequences Ω f j ℓ S d zero incl ur ru z ses

/-- For any fixed degree, finiteness with coefficients modulo ℓ propagates
to every precision along the actual geometric compact cohomology sequence. -/
theorem geometricCompactLevels_finite_of_modEll (d : ℕ) (red : HasFirstCoefficientReductions ℓ S)
    [Finite ((D d).obj (op 0))] (n : ℕ) : Finite ((D d).obj (op n)) := by
  let E := extensionByZero j.immersion ℤ_[ℓ]
  have : E.Additive := (extensionByZeroAdjunction j.immersion).left_adjoint_additive
  induction n with
  | zero => infer_instance
  | succ n ih =>
    obtain ⟨incl, _, _, z, ses⟩ := red n
    have h := arithmeticPullback_shortExact
      (fieldBaseChangeProj (Over.mk j.toBase) Ω) _ (EtaleLinearHom.shortExact_underlyingAbelian _
        (smallExtensionByZero_shortExact j.immersion ℤ_[ℓ] _ ses))
    let α := ((H d).map incl).hom.toAddMonoidHom
    let β := ((H d).map (S.map (homOfLE (Nat.zero_le (n+1))).op)).hom.toAddMonoidHom
    have ex : Function.Exact α β := (ShortComplex.ab_exact_iff_function_exact _).mp
      (Sheaf.H.longSequence_exact₂' h d)
    let : Fintype ((H d).obj (S.obj (op n))) := @Fintype.ofFinite _ ih
    let : Fintype ((H d).obj (S.obj (op 0))) := Fintype.ofFinite ((D d).obj (op 0))
    exact @Finite.of_fintype _ (AddGroup.fintypeOfKerEqRange α β ex.addMonoidHom_ker_eq)

section Lisse
variable (B : BigEtaleSite.{0}) (X : B.Scheme) (ℓ : ℕ)
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.obj X.property)
    (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [IsNoetherian X.obj] [Fact ℓ.Prime]


variable (F : LAdicSheaf B X ℓ)
  (S : ℕᵒᵖ ⥤ Sheaf X.obj.smallEtaleTopology (ModuleCat.{0} ℤ_[ℓ]))
  (e : S ⋙ sheafCompose X.obj.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} ℤ_[ℓ]) ≅
    LAdicSheaf.padicTower B X ℓ F)

variable {k : Type} [Field k] (Ω : Type) [Field Ω] [Algebra k Ω]
  (f : X.obj ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f))

include e in
/-- Division by ℓ on the kernel of first reduction on the original lisse curve. -/
theorem lisseGeometricCompactFirst_divide
    [PreirreducibleSpace (pullback f (specAlgebraMap k Ω) : Scheme.{0})]
    (nf : ¬ IsProper (pullback.snd f (specAlgebraMap k Ω))) (hF : F.IsLisse)
    (red : HasFirstCoefficientReductions ℓ S)
    (x : ↑(limit (smallGeometricCompactDiagram Ω f j ℓ 1 S)))
    (hx : limit.π (smallGeometricCompactDiagram Ω f j ℓ 1 S) (op 0) x = 0) :
    ∃ y, ℓ • y = x := by
  have : QuasiCompact j.immersion := AlgebraicGeometry.quasiCompact_of_noetherianSpace_source (X := X.obj) j.immersion
  have zero := geometricCompactDegreeZero_level Ω f j nf ℤ_[ℓ] (S.obj (op 0))
    (lisseSmallPadicLevel_locallyConstant B X ℓ F S e hF (op 0))
  unfold HasFirstCoefficientReductions at red
  choose incl ur ru z ses using red
  exact geometricCompactFirst_divide_of_coefficientSequences Ω f j ℓ S zero incl ur ru z ses x hx

include e in
/-- For a lisse tower with short exact coefficient reductions on a nonproper
preirreducible geometric fibre, precision ℓ alone suffices for finite generation of integral H¹_c. -/
theorem lisseGeometricCompactIntegralFirst_finite_of_modEll
    [PreirreducibleSpace (pullback f (specAlgebraMap k Ω) : Scheme.{0})]
    (nf : ¬ IsProper (pullback.snd f (specAlgebraMap k Ω))) (hF : F.IsLisse)
    (red : HasFirstCoefficientReductions ℓ S)
    [Finite ((smallGeometricCompactDiagram Ω f j ℓ 1 S).obj (op 0))] :
    Module.Finite ℤ_[ℓ] ↑(limit (smallGeometricCompactDiagram Ω f j ℓ 1 S)) := by
  exact adicTower_finite_of_firstReduction ℓ _
    (smallGeometricCompactLevel_annihilator B X ℓ F S e Ω f j 1)
    (lisseGeometricCompactFirst_divide B X ℓ F S e Ω f j nf hF red)

include e in
/-- For a lisse tower with short exact coefficient reductions on a nonproper
preirreducible geometric fibre, precision ℓ alone suffices for finiteness of H¹_c. -/
theorem lisseGeometricCompactFirst_finite_of_modEll
    [PreirreducibleSpace (pullback f (specAlgebraMap k Ω) : Scheme.{0})]
    (nf : ¬ IsProper (pullback.snd f (specAlgebraMap k Ω))) (hF : F.IsLisse)
    (red : HasFirstCoefficientReductions ℓ S)
    [Finite ((smallGeometricCompactDiagram Ω f j ℓ 1 S).obj (op 0))] :
    FiniteDimensional ℚ_[ℓ] (smallGeometricCompactRational Ω f j ℓ 1 S) := by
  have := lisseGeometricCompactIntegralFirst_finite_of_modEll B X ℓ F S e Ω f j nf hF red
  have : Module.Finite ℤ_[ℓ] (ULift.{1,0} ↑(limit (smallGeometricCompactDiagram Ω f j ℓ 1 S))) :=
    Module.Finite.equiv ULift.moduleEquiv.symm
  exact inferInstanceAs (Module.Finite ℚ_[ℓ]
    (TensorProduct ℤ_[ℓ] ℚ_[ℓ] (ULift.{1,0} ↑(limit (smallGeometricCompactDiagram Ω f j ℓ 1 S)))))

end Lisse

end DimensionGrowth.Deligne
