/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzCyclicMonodromyCompletion
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzCyclicMonodromyDegree
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzRowDeckTransitivity
public import StacksFrontier.AlgebraicGeometry.Curves.RiemannHurwitzFormula

/-! Degree one for the proper row cover under the two local ramification conditions. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.Discriminant
namespace DimensionGrowth.Katz
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
open EllipticArtinSchreier DimensionGrowth.Fourier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
section Completion
variable {K : Type} [Field K] [IsAlgClosed K] {D : Polynomial K}
local notation "P" => binaryProjectiveLine K
local instance : IsIntegral (P) := lineIntegral K
local instance : IsProper (lineBase K) := lineProper K
local instance : SmoothOfRelativeDimension 1 (lineBase K) := lineSmooth K
local instance : Smooth (lineBase K) := SmoothOfRelativeDimension.smooth 1 _
local instance : IsCurve K (lineBase K) := { topologicalKrullDim_eq_one := lineDimension K }
private theorem properIntegral_constants {X : Scheme.{0}} (g : X ⟶ Spec (.of K)) [IsIntegral X] [IsProper g] :
    IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop) := by
  let α := (Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop
  let : Algebra K Γ(X, ⊤) := α.hom.toAlgebra
  exact (ConcreteCategory.isIso_iff_bijective α).mpr
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp (finrank_globalSections_eq_one K g))

namespace RowCoverCompletion
variable {V : Scheme.{0}} {h : V ⟶ parameterOpen D} {r : ℕ}
attribute [local instance] finite curve smooth dominant rank

/-- A cover of the parameter line which is étale at the omitted finite points and
tamely ramified at infinity has degree one. -/
theorem degree_eq_one_of_tame (C : RowCoverCompletion h r) [Nonempty V] (nz : D ≠ 0)
    (punctures : ∀ a ∈ D.roots, ∀ x, C.projection x = parameterLineChart K (parameterClosedPoint K a) → EtaleAt C.projection x)
    (tame : ∀ x, C.projection x = (infinityClosedPoint K).val →
      ¬ ringChar ((binaryProjectiveLine K).residueField (C.projection x)) ∣ curveLocalIndex C.projection x) : r = 1 := by
  have : IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ (C.projection ≫ lineBase K).appTop) := C.constants_isIso
  have : IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ (lineBase K).appTop) := properIntegral_constants (lineBase K)
  have hurwitz := two_mul_genus_sub_two_eq_degreeOver_mul_add_finsum
    (C.projection ≫ lineBase K) (lineBase K) C.projection rfl C.differential_ne_zero
  have different := C.differentDegree_lt nz punctures tame
  rw [parameterLine_genus K, C.degree] at hurwitz
  simp only [Nat.cast_zero, mul_zero, zero_sub, neg_mul] at hurwitz
  let δ := ∑ᶠ x : {x : C.carrier // IsClosed ({x} : Set C.carrier)},
    letI : Algebra K (C.carrier.presheaf.stalk x.val) :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (C.projection ≫ lineBase K).appTop ≫ C.carrier.presheaf.germ ⊤ x.val (by simp)).hom.toAlgebra
    curveDifferentMultiplicity C.projection x.val * Module.finrank K (IsLocalRing.ResidueField (C.carrier.presheaf.stalk x.val))
  change δ < r at different
  change 2 * (genus (C.projection ≫ lineBase K) : ℤ) - 2 = -(2 * (r : ℤ)) + (δ : ℤ) at hurwitz
  omega

end RowCoverCompletion
end Completion

section Principal
variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of (Polynomial K))) [IsProper f]

local instance : IsDomain (Localization.Away (properLine_towerPrincipalLisse f 2).choose) :=
  Localization.Away.isDomain (properLine_towerPrincipalLisse f 2).choose_spec.1
open scoped IntermediateField
/-- The regular cover extends étale across the omitted finite points and its
indices above infinity satisfy the specified condition. -/
def CyclicRowBoundary (m q : ℕ) (atInfinity : binaryProjectiveLine K → ℕ → Prop) : Prop :=
  let D := (properLine_towerPrincipalLisse f 2).choose
  let E := cyclicRowMonodromyField f m q
  ∃ (Y : FiniteEtaleOver (parameterOpen D))
    (e : (finiteEtaleFiberFunctor (curveGeometricGenericPoint K (parameterCompactification K D).j)).obj Y ≃ Gal(E/RatFunc K)),
    ConnectedSpace Y.left ∧
    (∀ (σ : GeometricGroup K) y, e (curveGenericMonodromy K (parameterCompactification K D).j σ • y) = AlgEquiv.restrictNormalHom E σ * e y) ∧
    ∃ C : RowCoverCompletion Y.hom (Module.finrank (RatFunc K) E),
      (∀ a ∈ D.roots, ∀ x, C.projection x = parameterLineChart K (parameterClosedPoint K a) → EtaleAt C.projection x) ∧
      (∀ x, C.projection x = (infinityClosedPoint K).val →
        atInfinity (C.projection x) (curveLocalIndex C.projection x))

/-- The completion is unramified at finite points and tame above infinity. -/
def CyclicRowRamification (m q : ℕ) : Prop :=
  CyclicRowBoundary f m q (fun y e ↦ ¬ ringChar ((binaryProjectiveLine K).residueField y) ∣ e)

/-- The indices of the points over infinity divide the degree of the regular cover. -/
def CyclicRowIndexDivisibility (m q : ℕ) : Prop :=
  CyclicRowBoundary f m q (fun _ e ↦ e ∣ Module.finrank (RatFunc K) (cyclicRowMonodromyField f m q))

/-- The boundary hypothesis restricted to the finite punctures of the regular cover. -/
def CyclicRowFiniteEtale (m q : ℕ) : Prop :=
  CyclicRowBoundary f m q (fun _ _ ↦ True)

/-- All local indices over infinity divide the same regular-cover degree. -/
theorem cyclicRowIndices_of_finiteEtale (m q : ℕ) (h : CyclicRowFiniteEtale f m q) :
    CyclicRowIndexDivisibility f m q := by
  obtain ⟨Y,e,conn,act,C,fin,_⟩ := h
  refine ⟨Y,e,conn,act,C,fin,?_⟩
  have : CategoryTheory.PreGaloisCategory.IsGalois Y := rowCover_isGalois _ _ Y e act
  intro x hx
  apply RowCoverCompletion.index_dvd_degree Y C x
  rw [hx]
  exact (infinityClosedPoint K).property

omit [IsAlgClosed K] in
theorem cyclicRowRamification_of_indexDivisibility (m q : ℕ)
    (prime : (ringChar K).Prime) (degree : (ringChar K).Coprime (Module.finrank (RatFunc K) (cyclicRowMonodromyField f m q)))
    (h : CyclicRowIndexDivisibility f m q) : CyclicRowRamification f m q := by
  obtain ⟨Y,e,conn,action,C,fin,indices⟩ := h
  refine ⟨Y,e,conn,action,C,fin,?_⟩
  intro x hx divides
  let y := C.projection x
  let φ := ((Scheme.ΓSpecIso (.of K)).inv ≫ (lineBase K).appTop ≫ (binaryProjectiveLine K).Γevaluation y).hom
  have : CharP ((binaryProjectiveLine K).residueField y) (ringChar K) := charP_of_injective_ringHom φ.injective _
  have charEq := ringChar.eq ((binaryProjectiveLine K).residueField y) (ringChar K)
  exact prime.coprime_iff_not_dvd.mp degree ((charEq ▸ divides).trans (indices x hx))

/-- Finite étaleness at the omitted points and tameness at infinity force trivial
geometric action at every precision in the specified degree range. -/
theorem cyclicGenericAction_of_rowRamification (d : ℕ)
    (localData : ∀ m q : ℕ, d ≤ q → CyclicRowRamification f m q) : CyclicGenericAction f d := by
  apply (cyclicGenericAction_iff_monodromyDegree f d).mpr
  intro m q hq
  obtain ⟨Y, _, conn, _, C, finite, tame⟩ := localData m q hq
  have : Nonempty ((𝟭 Scheme).obj Y.left) := conn.toNonempty
  exact C.degree_eq_one_of_tame (properLine_towerPrincipalLisse f 2).choose_spec.1 finite tame

end Principal

open ProjectivePencil BettiPhaseGraph EllipticArtinSchreier DimensionGrowth.Fourier
open MvPolynomial

/-- The two local conditions on the regular covers of the actual pencils, with the original
degree range and uniform characteristic threshold. -/
def PencilRowBoundaryInRange (ι : Coeff →+* ℂ)
    (condition : ∀ {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}},
      (f : X ⟶ Spec (.of (Polynomial K))) → [IsProper f] → ℕ → ℕ → Prop) : Prop :=
  ∀ n, 4 ≤ n → n ≤ 6 → ∃ p₀ : ℕ, ∀ b ≤ n-3,
    ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k → ∀ (_odd : ringChar k ≠ 2)
      (Q F : Poly k (n+1)) (v : Vec k n) (hq : Q.IsHomogeneous 2) (hf : F.IsHomogeneous 3)
      (ψ : AddChar k ℂ) (c : ComplexWittCharacter (ι.comp (algebraMap ℚ_[2] Coeff)) ψ), ψ ≠ 1 → v ≠ 0 →
      let P := quadricCubic Q F v hq hf
      (∀ z : Alg k, P.memberGeometry z (n-3) b) → P.specializationRange (n-2+b) → PencilTwistControl P c →
      ∀ m q : ℕ, n-2+b ≤ q → condition (quadricCubic (geometric Q) (geometric F) (extendVec (algebraMap k (Alg k)) v)
        (hq.map _) (hf.map _)).projection m q

def PencilRowRamificationInRange (ι : Coeff →+* ℂ) : Prop :=
  PencilRowBoundaryInRange ι (fun f _ ↦ CyclicRowRamification f)

def PencilRowIndicesInRange (ι : Coeff →+* ℂ) : Prop :=
  PencilRowBoundaryInRange ι (fun f _ ↦ CyclicRowIndexDivisibility f)

theorem pencilChartInRange_of_rowRamification (ι : Coeff →+* ℂ)
    (h : PencilRowRamificationInRange ι) : PencilChartVanishingInRange ι := by
  apply pencilChartInRange_of_genericAction
  intro n lo hi
  obtain ⟨N,H⟩ := h n lo hi
  refine ⟨N,?_⟩
  intro b cap k _ _ large odd Q F v hq hf ψ c nt nv P geom sp ctl
  exact cyclicGenericAction_of_rowRamification _ _ (H b cap k large odd Q F v hq hf ψ c nt nv geom sp ctl)

/-- For the actual geometric pencils the characteristic is already prime to
the monodromy degree. It suffices to compare every local index at infinity
with that degree and check étaleness at the finite punctures. -/
theorem pencilChartInRange_of_rowIndices (ι : Coeff →+* ℂ)
    (h : PencilRowIndicesInRange ι) : PencilChartVanishingInRange ι := by
  apply pencilChartInRange_of_rowRamification
  intro n lo hi
  obtain ⟨N,H⟩ := h n lo hi
  obtain ⟨M,primeTo⟩ := quadricCubic_monodromyDegree_primeTo_uniform n
  refine ⟨max N M,?_⟩
  intro b cap k _ _ large odd Q F v hq hf ψ c nt nv P geom sp ctl m q high
  have charEq := ringChar.eq (Alg k) (ringChar k)
  have charLarge : M < ringChar (Alg k) := charEq ▸ (le_max_right ..).trans_lt large
  apply cyclicRowRamification_of_indexDivisibility
  · rw [charEq]
    exact (FiniteField.card k (ringChar k)).choose_spec.1
  · exact primeTo (Alg k) charLarge _ _ _ (hq.map _) (hf.map _) m q
  · exact H b cap k ((le_max_left ..).trans_lt large) odd Q F v hq hf ψ c nt nv geom sp ctl m q high

/-- For these pencils the only local input remaining is étaleness over the
finite roots omitted from the common open of the cyclic rows. -/
def PencilFinitePuncturesInRange (ι : Coeff →+* ℂ) : Prop :=
  PencilRowBoundaryInRange ι (fun f _ ↦ CyclicRowFiniteEtale f)

theorem pencilChartInRange_of_finitePunctures (ι : Coeff →+* ℂ)
    (h : PencilFinitePuncturesInRange ι) : PencilChartVanishingInRange ι := by
  apply pencilChartInRange_of_rowIndices
  intro n lo hi
  obtain ⟨N,H⟩ := h n lo hi
  refine ⟨N,?_⟩
  intro b cap k _ _ large odd Q F v hq hf ψ c nt nv P geom sp ctl m q high
  exact cyclicRowIndices_of_finiteEtale _ m q
    (H b cap k large odd Q F v hq hf ψ c nt nv geom sp ctl m q high)

end DimensionGrowth.Katz
