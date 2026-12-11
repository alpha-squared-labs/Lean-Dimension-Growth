/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.MorphismMap
public import StacksFrontier.AlgebraicGeometry.Picard.FrobeniusTorsion

/-! The automorphism of a geometric fibre induced by the source-field Frobenius. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Stacks.Frobenius

universe u

namespace AlgebraicGeometry

/-! ### Automorphisms of a geometric point -/

section SourceAut

variable {S : Scheme.{u}} [ConnectedSpace S] (z : GeometricPoint S)

/-- An automorphism `α` of the source `Spec Ω` of a geometric point `z` over `S` acts on every
geometric fibre at `z` by precomposition, naturally in the cover: an element of `π₁(S, z)`. -/
def GeometricPoint.sourceAutElement (α : z.source ≅ z.source) (hα : α.hom ≫ z.hom = z.hom) :
    EtaleFundamentalGroup S z :=
  Aut.of <| NatIso.ofComponents (fun V => Equiv.toIso
    { toFun := fun q => ⟨α.hom ≫ q.val, by rw [Category.assoc, q.property, hα]⟩
      invFun := fun q => ⟨α.inv ≫ q.val, by
        rw [Category.assoc, q.property]
        exact (Iso.inv_comp_eq α).2 hα.symm⟩
      left_inv := fun q => Subtype.ext (by simp)
      right_inv := fun q => Subtype.ext (by simp) })
    (fun {V W} g => by
      ext q
      exact Subtype.ext (Category.assoc _ _ _).symm)

/-- The element given by an automorphism of the source acts by precomposition. -/
theorem GeometricPoint.sourceAutElement_app_coe (α : z.source ≅ z.source)
    (hα : α.hom ≫ z.hom = z.hom) (V : FiniteEtaleOver S) (q : finiteEtaleFiber z V) :
    (((z.sourceAutElement α hα).asIso.app V).hom q).val = α.hom ≫ q.val :=
  rfl

end SourceAut

/-! ### The Frobenius of a finite field -/

section FiniteField

variable {k : Type u} [Field k] [Fintype k] (p n : ℕ) [Fact p.Prime] [CharP k p]

omit [Fintype k] [Fact (Nat.Prime p)] in
/-- The residue field of a geometric point of the spectrum of a field of characteristic `p` has
characteristic `p`. -/
theorem GeometricPoint.charP_residueField (z : GeometricPoint (Spec (.of k))) :
    CharP z.residueField p :=
  charP_of_injective_ringHom (Spec.preimage z.hom).hom.injective p

/-- The `n`-fold absolute Frobenius of a scheme over a finite field with `p ^ n` elements,
iterated `d` times, is a morphism over the field. -/
theorem absoluteFrobeniusPow_mul_comp_hom (hq : Fintype.card k = p ^ n)
    (V : Over (Spec (.of k))) (d : ℕ) :
    absoluteFrobeniusPow V.left p (isInCharacteristic_of_over V) (n * d) ≫ V.hom = V.hom := by
  have key (a : k) : ((Scheme.ΓSpecIso (.of k)).inv ≫ V.hom.appTop).hom a ^ p ^ (n * d) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ V.hom.appTop).hom a := by
    rw [← map_pow, pow_mul, ← hq, FiniteField.pow_card_pow]
  refine ext_to_Spec ?_
  change ((Scheme.ΓSpecIso (.of k)).inv ≫
      (absoluteFrobeniusPow V.left p (isInCharacteristic_of_over V) (n * d) ≫ V.hom).appTop :
        CommRingCat.of k ⟶ Γ(V.left, ⊤)) = (Scheme.ΓSpecIso (.of k)).inv ≫ V.hom.appTop
  rw [Scheme.Hom.comp_appTop, ← Category.assoc]
  ext a
  rw [CommRingCat.comp_apply, absoluteFrobeniusPow_appTop_apply]
  exact key a

/-- The `n d`-fold absolute Frobenius of a finite étale cover of `Spec k`, `#k = p ^ n`, as an
endomorphism of the cover. -/
def frobeniusCoverEnd (hq : Fintype.card k = p ^ n) (V : FiniteEtaleOver (Spec (.of k)))
    (d : ℕ) : V ⟶ V :=
  MorphismProperty.Over.homMk
    (absoluteFrobeniusPow V.left p (isInCharacteristic_of_over (Over.mk V.hom)) (n * d))
    (absoluteFrobeniusPow_mul_comp_hom p n hq (Over.mk V.hom) d)

/-- The `p ^ n`-th power automorphism of the source of a geometric point. -/
def frobeniusSourceIso (z : GeometricPoint (Spec (.of k))) : z.source ≅ z.source :=
  haveI := z.charP_residueField p
  Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso (iterateFrobeniusEquiv z.residueField p n)).op

omit [Fintype k] in
/-- The morphism underlying `frobeniusSourceIso p n z` is the spectrum of the `p ^ n`-th power
map of the residue field of `z`. -/
theorem frobeniusSourceIso_hom (z : GeometricPoint (Spec (.of k))) :
    haveI := z.charP_residueField p
    (frobeniusSourceIso p n z).hom =
      Spec.map (CommRingCat.ofHom (iterateFrobenius z.residueField p n)) :=
  rfl

omit [Fintype k] in
/-- The spectrum of the `p ^ m`-th power map of the residue field of a geometric point is the
`m`-fold absolute Frobenius of its source. -/
theorem specMap_iterateFrobenius_eq (z : GeometricPoint (Spec (.of k))) (m : ℕ) :
    haveI := z.charP_residueField p
    Spec.map (CommRingCat.ofHom (iterateFrobenius z.residueField p m)) =
      absoluteFrobeniusPow z.source p
        (Stacks.Frobenius.isInCharacteristic_spec z.residueField p) m := by
  have := z.charP_residueField p
  exact specMap_eq_absoluteFrobeniusPow _ p m _ fun a => rfl

/-- The Frobenius of `Ω` lies over `Spec k`: it fixes the image of `k`. -/
theorem frobeniusSourceIso_hom_comp (hq : Fintype.card k = p ^ n)
    (z : GeometricPoint (Spec (.of k))) : (frobeniusSourceIso p n z).hom ≫ z.hom = z.hom := by
  have := z.charP_residueField p
  rw [frobeniusSourceIso_hom, ← Spec.map_preimage z.hom, ← Spec.map_comp]
  congr 1
  ext a
  change (Spec.preimage z.hom).hom a ^ p ^ n = (Spec.preimage z.hom).hom a
  rw [← map_pow, ← hq, FiniteField.pow_card]

/-- **The Frobenius of a finite field** `k` with `p ^ n` elements in `π₁(Spec k, z)`: it acts on
geometric fibres by precomposition with the `p ^ n`-th power map of the residue field of `z`. -/
@[sga "7 IX 4.3"]
def finiteFieldFrobenius (hq : Fintype.card k = p ^ n) (z : GeometricPoint (Spec (.of k))) :
    EtaleFundamentalGroup (Spec (.of k)) z :=
  z.sourceAutElement (frobeniusSourceIso p n z) (frobeniusSourceIso_hom_comp p n hq z)

end FiniteField
end AlgebraicGeometry
end
