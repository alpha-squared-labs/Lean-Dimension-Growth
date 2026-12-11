/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.ConjugateRankThreeClasses
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareFibreRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights

/-! An irreducible polar in a one-dimensional pencil need only be
irreducible over the original number field. Two actual points in the
fibre supply anchors with a nonvertex difference. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

@[expose] def polarCutClassPoints {k : Type} [Field k] {n : ℕ}
    (keep : Poly k n → Prop) (F : Poly k n) (D : Submodule k (Vec k n)) (X : Set (Vec k n)) : Set (Vec k n) :=
  {p ∈ X | let V := quotientFibreSpan D X p
    (∃ v∈V,v∉vertex F) ∧ ∀ v∈V,v∉vertex F → keep (polar F v)}

@[expose] def irreduciblePolarClassPoints {k : Type} [Field k] {n : ℕ} (F : Poly k n)
    (D : Submodule k (Vec k n)) (X : Set (Vec k n)) : Set (Vec k n) :=
  polarCutClassPoints Irreducible F D X

/-- In each class, two anchors encode every point by its difference
from one of them. The difference is integral and its polar meets the chosen condition. -/
private theorem twoAnchorEncodings {K : Type} [Field K] [NumberField K] {n : ℕ}
    (keep : Poly K n → Prop) (F : Poly K n) (D : Submodule K (Vec K n)) (X : Set (Vec K n)) (B : ℝ)
    (hom : F.IsHomogeneous 3) (sing : (D:Set _)⊆singularCone F) (one : 1≤B) (box : X⊆zeroBox F B)
    (q : Vec K n ⧸ D) : ∃ (tag : Vec K n → Fin 2) (f : Vec K n → Vec K n),
      Set.InjOn (fun x ↦ (tag x,f x)) {x ∈ polarCutClassPoints keep F D X | D.mkQ x=q} ∧
      ∀ x∈polarCutClassPoints keep F D X,D.mkQ x=q → f x∈D ∧
        f x∈integralBox K n ((2:ℝ)^finrank ℚ K*B) ∧ keep (polar F (f x)) ∧
        eval x (polar F (f x))=0 := by
  classical
  let T := polarCutClassPoints keep F D X
  by_cases inhabited : ∃ p∈T,D.mkQ p=q
  · obtain ⟨p,hp,rfl⟩ := inhabited
    let V := quotientFibreSpan D X p
    let Y := {x∈X | D.mkQ x=D.mkQ p}
    let Z := (Fintype.linearCombination K (fun i ↦ pderiv i F)).ker
    have vert (z) : z∈Z ↔ z∈vertex F := Iff.rfl
    obtain ⟨⟨w,hw,nw⟩,irreducible⟩ := hp.2
    obtain ⟨a,ha,apart⟩ : ∃ a∈Y,a-p∉Z := by
      by_contra! same
      have sub : V≤Z := Submodule.span_le.mpr (by rintro _ ⟨x,hx,rfl⟩; exact same x hx)
      exact nw ((vert _).mp (sub hw))
    let tag (x : Vec K n) : Fin 2 := if p-x ∈ Z then 1 else 0
    let anchor (i : Fin 2) := ![p,a] i
    let f (x : Vec K n) := anchor (tag x)-x
    refine ⟨tag,f,?_,?_⟩
    · rintro x _ y _ eq
      have t := congrArg Prod.fst eq
      have e := congrArg Prod.snd eq
      change tag x=tag y at t
      change anchor (tag x)-x=anchor (tag y)-y at e
      rw [t] at e
      exact sub_right_inj.mp e
    · intro x hx cls
      have origin : p∈Y := ⟨hp.1,rfl⟩
      have ax : anchor (tag x)∈Y := by by_cases h : p-x∈Z <;> simp [tag,h,anchor,origin,ha]
      have xx : x∈Y := ⟨hx.1,cls⟩
      have diff (z) (hz : z∈Y) : z-p∈V := Submodule.subset_span ⟨z,hz,rfl⟩
      have inV : f x∈V := by
        simpa [f] using V.sub_mem (diff _ ax) (diff _ xx)
      have inD : f x∈D := (Submodule.Quotient.mk_eq_zero D).mp (by
        change D.mkQ (anchor (tag x)-x)=0
        rw [map_sub,ax.2,cls,sub_self])
      have active : f x∉Z := by
        by_cases same : p-x∈Z
        · intro zero
          have az : a-x∈Z := by simpa [f,anchor,tag,same] using zero
          exact apart (by simpa using Z.sub_mem az same)
        · simp [f,anchor,tag,same]
      exact ⟨inD,integralDifference_mem (zero_le_one.trans one) (box ax.1).1 (box xx.1).1,
        irreducible _ inV active,smallRadical_actualPolar hom (box ax.1).2 (box xx.1).2 (sing inD)⟩
  · refine ⟨0,0,?_,?_⟩
    · intro x hx; exact False.elim (inhabited ⟨x,hx.1,hx.2⟩)
    · intro x hx eq; exact False.elim (inhabited ⟨x,hx,eq⟩)

private theorem polarCutClass_count (K : Type) [Field K] [NumberField K] (n : ℕ) (η : ℝ)
    (keep : Poly K n → Prop) (e : ℝ) (he : 0<e)
    (images : ∀ (F : Poly K n) (D U : Submodule K (Vec K n)) (B : ℝ) (X : Set (Vec K n)) (h : Vec K n),
      F.IsHomogeneous 3 → (D:Set _)⊆singularCone F → U≤D → h∈D → keep (polar F h) → 2≤B →
      X⊆integralBox K n B → CardBound (U.mkQ '' {x∈X | eval x (polar F h)=0})
        (e*planeHeight U*B^((n:ℝ)-finrank K U-2+η))) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (D : Submodule K (Vec K n)) (B : ℝ) (X : Set (Vec K n)),
      F.IsHomogeneous 3 → (D : Set _) ⊆ singularCone F → 2 ≤ B → X ⊆ zeroBox F B →
      CardBound (polarCutClassPoints keep F D X) (C*B^((n:ℝ)-2+η)) := by
  classical
  let c := (2:ℝ)^finrank ℚ K
  have hc : 1≤c := one_le_pow₀ (by norm_num)
  obtain ⟨d,hd,directions⟩ := shortSubspaceBox_count latticeMinima K n
  let a := d*c^n
  have ap : 0 < a := mul_pos (zero_lt_one.trans_le hd) (pow_pos (zero_lt_one.trans_le hc) _)
  refine ⟨a*(2*e),by positivity,?_⟩
  intro F D B X hom singular two box
  have one : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le one
  let T := polarCutClassPoints keep F D X
  let U := integralBoxSpan D (c*B)
  let j := finrank K U
  let J := planeHeight U
  have jp : 0 < J := Height.mulHeight_pos _
  let E := e*J*B^((n:ℝ)-j-2+η)
  have ep : 0 ≤ E := by dsimp only [E]; positivity
  have sub : U ≤ D := integralBoxSpan_le .. 
  let G := {h ∈ D | h ∈ integralBox K n (c*B) ∧ keep (polar F h)}
  have short : CardBound G (a*B^j/J) := by
    apply ((directions D (c*B) (one_le_mul_of_one_le_of_one_le hc one)).subset
      (S:=G) (fun _ hh ↦ ⟨hh.1,hh.2.1⟩)).weaken
    change d*(c*B)^j/J ≤ (d*c^n)*B^j/J
    rw [mul_pow,← mul_assoc]
    apply div_le_div_of_nonneg_right _ jp.le
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg bp.le _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc (U.finrank_le.trans_eq (finrank_fin_fun K))) (zero_le_one.trans hd)
  choose tag f inj good using twoAnchorEncodings keep F D X B hom singular one box
  let part (h : G) := {x ∈ T | f (D.mkQ x) x = h.val}
  have all : CardBound T ((a*B^j/J)*(2*E)) := by
    refine cardBound_of_set_cover short T part ?_ (by positivity) ?_
    · intro x hx
      have ⟨dmem,small,geom,_⟩ := good _ x hx rfl
      exact ⟨⟨_,dmem,small,geom⟩,hx,rfl⟩
    · intro h
      let cut := {x ∈ X | eval x (polar F h.val)=0}
      let π := U.liftQ D.mkQ (by simpa only [Submodule.ker_mkQ] using sub)
      have bound : CardBound (U.mkQ '' cut) E :=
        images F D U B X h hom singular sub h.property.1 h.property.2.2 two (fun _ hx ↦ (box hx).1)
      have imgs : CardBound (π '' (U.mkQ '' cut)) E := ⟨bound.1.image _,
        (Nat.cast_le.mpr (Set.ncard_image_le bound.1)).trans bound.2⟩
      let cells (i : Fin 2) := {x ∈ part h | tag (D.mkQ x) x=i}
      have single (i) : CardBound (cells i) E := by
        have maps : Set.MapsTo D.mkQ (cells i) (π '' (U.mkQ '' cut)) := by
          rintro x ⟨⟨hx,eq⟩,_⟩
          have zero := (good _ x hx rfl).2.2.2
          rw [eq] at zero
          exact ⟨U.mkQ x,Set.mem_image_of_mem U.mkQ (show x ∈ cut from ⟨hx.1,zero⟩),rfl⟩
        have unique : (cells i).InjOn D.mkQ := by
          rintro x ⟨⟨hx,hf⟩,ht⟩ y ⟨⟨hy,hf'⟩,ht'⟩ eq
          apply inj (D.mkQ x) (show x ∈ {z ∈ T | D.mkQ z=D.mkQ x} from ⟨hx,rfl⟩)
            (show y ∈ {z ∈ T | D.mkQ z=D.mkQ x} from ⟨hy,eq.symm⟩)
          rw [← eq] at hf' ht'
          exact Prod.ext (ht.trans ht'.symm) (hf.trans hf'.symm)
        exact ⟨Set.Finite.of_injOn maps unique imgs.1,(Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn _ maps unique imgs.1)).trans imgs.2⟩
      simpa only [Fintype.card_fin,Nat.cast_ofNat] using
        cardBound_of_finite_cover (part h) cells (fun x hx ↦ ⟨_,hx,rfl⟩) single
  apply all.weaken
  have exponent : (n:ℝ)-2+η=j+((n:ℝ)-j-2+η) := by ring
  rw [exponent,Real.rpow_add bp,Real.rpow_natCast]
  change a*B^j/J*(2*(e*J*B^((n:ℝ)-j-2+η))) ≤ _
  exact le_of_eq (by field_simp [jp.ne'])


/-- Uniform counting in the original coordinates, including irreducible
rank-two polar quadrics whose two geometric factors are conjugate. -/
theorem irreduciblePolarClass_count (K : Type) [Field K] [NumberField K] (n : ℕ) (η : ℝ) (pos : 0<η) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (D : Submodule K (Vec K n)) (B : ℝ) (X : Set (Vec K n)),
      F.IsHomogeneous 3 → (D : Set _) ⊆ singularCone F → 2 ≤ B → X ⊆ zeroBox F B →
      CardBound (irreduciblePolarClassPoints F D X) (C*B^((n:ℝ)-2+η)) := by
  obtain ⟨a,ha,images⟩ := smallRadical_nonsplitPolarImage latticeMinima K n η pos
  exact polarCutClass_count K n η Irreducible a ha images

/-- If every nonzero polar of the actual difference space is an
irreducible binary quadric over the ground field, the linear-subspace
count on its rational zero set incurs no epsilon loss. -/
theorem nonsplitBinaryPolarClass_sharp (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (D : Submodule K (Vec K n)) (B : ℝ) (X : Set (Vec K n)),
      F.IsHomogeneous 3 → (D:Set _)⊆singularCone F → 2≤B → X⊆zeroBox F B →
      CardBound (polarCutClassPoints (fun q ↦ Irreducible q ∧ effective q≤2) F D X)
        (C*B^((n:ℝ)-2)) := by
  obtain ⟨c,hc,pack⟩ := shortSubspaceBox_count latticeMinima K n
  obtain ⟨a,ha,quotient⟩ := quotientPolarImages_of_ambient K n ((n:ℝ)-2) c (zero_lt_one.trans_le hc)
  have assemble := polarCutClass_count K n 0 (fun q ↦ Irreducible q ∧ effective q≤2) a ha
  apply (by simpa only [add_zero] using assemble : _ → _)
  rintro F D U B X h hom sing sub mem ⟨irr,small⟩ two box
  obtain ⟨V,dim,van⟩ := nonsplitQuadric_vertexZeros (cubicPolar_homogeneous hom h) irr small
  rw [show (n:ℝ)-finrank K U-2=(n:ℝ)-2-finrank K U by ring]
  apply quotient U B {x∈X | eval x (polar F h)=0} (V:Set _) two (fun _ hx ↦ box hx.1)
  · exact fun x hx u hu ↦ van _ ((singularSpace_radicalPolarShift hom D sing mem (sub hu) x).trans hx.2)
  · intro b hb
    have one : 1≤b := by linarith
    let E := integralBoxSpan V b
    have size : finrank K E+2≤n := (Nat.add_le_add_right (Submodule.finrank_mono (integralBoxSpan_le V b)) 2).trans dim
    apply (pack V b one).weaken
    change c*b^(finrank K E)/planeHeight E≤_
    apply (div_le_self (mul_nonneg (zero_le_one.trans hc) (pow_nonneg (zero_le_one.trans one) _))
      (Height.one_le_mulHeight _)).trans
    rw [←Real.rpow_natCast]
    have realSize : (finrank K E:ℝ)+2≤n := by exact_mod_cast size
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (by linarith)) (zero_le_one.trans hc)

/-- A single irreducible member of the actual one-dimensional polar
pencil controls the entire class, including the choice of anchor. -/
theorem directionalRank_one_mem_irreduciblePolarClassPoints {K : Type} [Field K] {n : ℕ}
    {F : Poly K n} (hom : F.IsHomogeneous 3) {D : Submodule K (Vec K n)} {X : Set (Vec K n)}
    {x : Vec K n} (hx : x∈X) (rank : directionalRank F (quotientFibreSpan D X x)=1)
    (witness : ∃ h∈quotientFibreSpan D X x,Irreducible (polar F h)) :
    x∈irreduciblePolarClassPoints F D X := by
  obtain ⟨h,hh,irr⟩ := witness
  have active : h∉vertex F := irr.ne_zero
  obtain ⟨q,_,_,all⟩ := directionalRank_one_quadric hom _ rank
  obtain ⟨a,nz,eq⟩ := all h hh active
  have equ (t : K) (unit : t≠0) : Irreducible (t • q) ↔ Irreducible q := by
    rw [smul_eq_C_mul]
    exact irreducible_isUnit_mul (unit.isUnit.map C)
  have hq : Irreducible q := (equ a nz).mp (eq ▸ irr)
  refine ⟨hx,⟨h,hh,active⟩,?_⟩
  intro v hv nv
  obtain ⟨t,nt,scalar⟩ := all v hv nv
  exact scalar ▸ (equ t nt).mpr hq

end DimensionGrowth
