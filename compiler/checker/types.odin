package checker

import "../ast"
import "../jsnum"

Node :: ast.Node
Symbol :: ast.Symbol
Symbol_Table :: ast.Symbol_Table
Symbol_Flags :: ast.Symbol_Flags
Kind :: ast.Kind

// ---------------------------------------------------------------------------
// TypeFlags

Type_Flags :: distinct u32

TF_Any              :: Type_Flags(1 << 0)
TF_Unknown          :: Type_Flags(1 << 1)
TF_String           :: Type_Flags(1 << 2)
TF_Number           :: Type_Flags(1 << 3)
TF_Boolean          :: Type_Flags(1 << 4)
TF_Enum             :: Type_Flags(1 << 5)
TF_BigInt           :: Type_Flags(1 << 6)
TF_String_Literal   :: Type_Flags(1 << 7)
TF_Number_Literal   :: Type_Flags(1 << 8)
TF_Boolean_Literal  :: Type_Flags(1 << 9)
TF_Enum_Literal     :: Type_Flags(1 << 10)
TF_BigInt_Literal   :: Type_Flags(1 << 11)
TF_ES_Symbol        :: Type_Flags(1 << 12)
TF_Unique_ES_Symbol :: Type_Flags(1 << 13)
TF_Void             :: Type_Flags(1 << 14)
TF_Undefined        :: Type_Flags(1 << 15)
TF_Null             :: Type_Flags(1 << 16)
TF_Never            :: Type_Flags(1 << 17)
TF_Type_Parameter   :: Type_Flags(1 << 18)
TF_Object           :: Type_Flags(1 << 19)
TF_Union            :: Type_Flags(1 << 20)
TF_Intersection     :: Type_Flags(1 << 21)
TF_Index            :: Type_Flags(1 << 22)
TF_Indexed_Access   :: Type_Flags(1 << 23)
TF_Conditional      :: Type_Flags(1 << 24)
TF_Substitution     :: Type_Flags(1 << 25)
TF_Non_Primitive    :: Type_Flags(1 << 26)
TF_Template_Literal :: Type_Flags(1 << 27)
TF_String_Mapping   :: Type_Flags(1 << 28)
TF_Reserved1        :: Type_Flags(1 << 29)
TF_Reserved2        :: Type_Flags(1 << 30)

TF_Any_Or_Unknown :: TF_Any | TF_Unknown
TF_Nullable :: TF_Undefined | TF_Null
TF_Literal :: TF_String_Literal | TF_Number_Literal | TF_BigInt_Literal | TF_Boolean_Literal
TF_Unit :: TF_Enum | TF_Literal | TF_Unique_ES_Symbol | TF_Nullable
TF_Freshable :: TF_Enum | TF_Literal
TF_String_Or_Number_Literal :: TF_String_Literal | TF_Number_Literal
TF_String_Or_Number_Literal_Or_Unique :: TF_String_Literal | TF_Number_Literal | TF_Unique_ES_Symbol
TF_Definitely_Falsy :: TF_String_Literal | TF_Number_Literal | TF_BigInt_Literal | TF_Boolean_Literal | TF_Void | TF_Undefined | TF_Null
TF_Possibly_Falsy :: TF_Definitely_Falsy | TF_String | TF_Number | TF_BigInt | TF_Boolean
TF_Intrinsic :: TF_Any | TF_Unknown | TF_String | TF_Number | TF_BigInt | TF_Boolean | TF_Boolean_Literal | TF_ES_Symbol | TF_Void | TF_Undefined | TF_Null | TF_Never | TF_Non_Primitive
TF_String_Like :: TF_String | TF_String_Literal | TF_Template_Literal | TF_String_Mapping
TF_Number_Like :: TF_Number | TF_Number_Literal | TF_Enum
TF_BigInt_Like :: TF_BigInt | TF_BigInt_Literal
TF_Boolean_Like :: TF_Boolean | TF_Boolean_Literal
TF_Enum_Like :: TF_Enum | TF_Enum_Literal
TF_ES_Symbol_Like :: TF_ES_Symbol | TF_Unique_ES_Symbol
TF_Void_Like :: TF_Void | TF_Undefined
TF_Primitive :: TF_String_Like | TF_Number_Like | TF_BigInt_Like | TF_Boolean_Like | TF_Enum_Like | TF_ES_Symbol_Like | TF_Void_Like | TF_Null
TF_Definitely_Non_Nullable :: TF_String_Like | TF_Number_Like | TF_BigInt_Like | TF_Boolean_Like | TF_Enum_Like | TF_ES_Symbol_Like | TF_Object | TF_Non_Primitive
TF_Disjoint_Domains :: TF_Non_Primitive | TF_String_Like | TF_Number_Like | TF_BigInt_Like | TF_Boolean_Like | TF_ES_Symbol_Like | TF_Void_Like | TF_Null
TF_Union_Or_Intersection :: TF_Union | TF_Intersection
TF_Structured_Type :: TF_Object | TF_Union | TF_Intersection
TF_Type_Variable :: TF_Type_Parameter | TF_Indexed_Access
TF_Instantiable_Non_Primitive :: TF_Type_Variable | TF_Conditional | TF_Substitution
TF_Instantiable_Primitive :: TF_Index | TF_Template_Literal | TF_String_Mapping
TF_Instantiable :: TF_Instantiable_Non_Primitive | TF_Instantiable_Primitive
TF_Structured_Or_Instantiable :: TF_Structured_Type | TF_Instantiable
TF_Object_Flags_Type :: TF_Any | TF_Nullable | TF_Never | TF_Object | TF_Union | TF_Intersection
TF_Simplifiable :: TF_Indexed_Access | TF_Conditional
TF_Singleton :: TF_Any | TF_Unknown | TF_String | TF_Number | TF_Boolean | TF_BigInt | TF_ES_Symbol | TF_Void | TF_Undefined | TF_Null | TF_Never | TF_Non_Primitive
TF_Narrowable :: TF_Any | TF_Unknown | TF_Structured_Or_Instantiable | TF_String_Like | TF_Number_Like | TF_BigInt_Like | TF_Boolean_Like | TF_ES_Symbol | TF_Unique_ES_Symbol | TF_Non_Primitive
TF_Includes_Mask :: TF_Any | TF_Unknown | TF_Primitive | TF_Never | TF_Object | TF_Union | TF_Intersection | TF_Non_Primitive | TF_Template_Literal | TF_String_Mapping
TF_Includes_Missing_Type :: TF_Type_Parameter
TF_Includes_Non_Widening_Type :: TF_Index
TF_Includes_Wildcard :: TF_Indexed_Access
TF_Includes_Empty_Object :: TF_Conditional
TF_Includes_Instantiable :: TF_Substitution
TF_Includes_Constrained_Type_Variable :: TF_Reserved1
TF_Includes_Error :: TF_Reserved2
TF_Not_Primitive_Union :: TF_Any | TF_Unknown | TF_Void | TF_Never | TF_Object | TF_Intersection | TF_Includes_Instantiable

// ---------------------------------------------------------------------------
// ObjectFlags

Object_Flags :: distinct u32

OF_Class            :: Object_Flags(1 << 0)
OF_Interface        :: Object_Flags(1 << 1)
OF_Reference        :: Object_Flags(1 << 2)
OF_Tuple            :: Object_Flags(1 << 3)
OF_Anonymous        :: Object_Flags(1 << 4)
OF_Mapped           :: Object_Flags(1 << 5)
OF_Instantiated     :: Object_Flags(1 << 6)
OF_Object_Literal   :: Object_Flags(1 << 7)
OF_Evolving_Array   :: Object_Flags(1 << 8)
OF_Object_Literal_Pattern_With_Computed_Properties :: Object_Flags(1 << 9)
OF_Reverse_Mapped   :: Object_Flags(1 << 10)
OF_Jsx_Attributes   :: Object_Flags(1 << 11)
OF_JS_Literal       :: Object_Flags(1 << 12)
OF_Fresh_Literal    :: Object_Flags(1 << 13)
OF_Array_Literal    :: Object_Flags(1 << 14)
OF_Primitive_Union  :: Object_Flags(1 << 15)
OF_Contains_Widening_Type :: Object_Flags(1 << 16)
OF_Contains_Object_Or_Array_Literal :: Object_Flags(1 << 17)
OF_Non_Inferrable_Type :: Object_Flags(1 << 18)
OF_Could_Contain_Type_Variables_Computed :: Object_Flags(1 << 19)
OF_Could_Contain_Type_Variables :: Object_Flags(1 << 20)
OF_Single_Signature_Type :: Object_Flags(1 << 27)
OF_Class_Or_Interface :: OF_Class | OF_Interface
OF_Requires_Widening :: OF_Contains_Widening_Type | OF_Contains_Object_Or_Array_Literal
OF_Propagating_Flags :: OF_Contains_Widening_Type | OF_Contains_Object_Or_Array_Literal | OF_Non_Inferrable_Type
OF_Instantiated_Mapped :: OF_Mapped | OF_Instantiated
OF_Object_Type_Kind_Mask :: OF_Class_Or_Interface | OF_Reference | OF_Tuple | OF_Anonymous | OF_Mapped | OF_Reverse_Mapped | OF_Evolving_Array
// TypeFlags.Object
OF_Contains_Spread  :: Object_Flags(1 << 21)
OF_Object_Rest_Type :: Object_Flags(1 << 22)
OF_Instantiation_Expression_Type :: Object_Flags(1 << 23)
OF_Is_Class_Instance_Clone :: Object_Flags(1 << 24)
// TypeFlags.Object and ObjectFlags.Reference
OF_Identical_Base_Type_Calculated :: Object_Flags(1 << 25)
OF_Identical_Base_Type_Exists :: Object_Flags(1 << 26)
// TypeFlags.UnionOrIntersection or TypeFlags.Substitution
OF_Is_Generic_Type_Computed :: Object_Flags(1 << 21)
OF_Is_Generic_Object_Type :: Object_Flags(1 << 22)
OF_Is_Generic_Index_Type :: Object_Flags(1 << 23)
OF_Is_Generic_Type :: OF_Is_Generic_Object_Type | OF_Is_Generic_Index_Type
// TypeFlags.Union
OF_Contains_Intersections :: Object_Flags(1 << 24)
OF_Is_Unknown_Like_Union_Computed :: Object_Flags(1 << 25)
OF_Is_Unknown_Like_Union :: Object_Flags(1 << 26)
// TypeFlags.Intersection
OF_Is_Never_Intersection_Computed :: Object_Flags(1 << 24)
OF_Is_Never_Intersection :: Object_Flags(1 << 25)
OF_Is_Constrained_Type_Variable :: Object_Flags(1 << 26)

// ---------------------------------------------------------------------------
// CheckFlags (on transient symbols, ast.Symbol.check_flags)

CF_Instantiated       :: u32(1 << 0)
CF_Synthetic_Property :: u32(1 << 1)
CF_Synthetic_Method   :: u32(1 << 2)
CF_Readonly           :: u32(1 << 3)
CF_Read_Partial       :: u32(1 << 4)
CF_Write_Partial      :: u32(1 << 5)
CF_Has_Non_Uniform_Type :: u32(1 << 6)
CF_Has_Literal_Type   :: u32(1 << 7)
CF_Contains_Public    :: u32(1 << 8)
CF_Contains_Protected :: u32(1 << 9)
CF_Contains_Private   :: u32(1 << 10)
CF_Contains_Static    :: u32(1 << 11)
CF_Late               :: u32(1 << 12)
CF_Reverse_Mapped     :: u32(1 << 13)
CF_Optional_Parameter :: u32(1 << 14)
CF_Rest_Parameter     :: u32(1 << 15)
CF_Deferred_Type      :: u32(1 << 16)
CF_Has_Never_Type     :: u32(1 << 17)
CF_Mapped             :: u32(1 << 18)
CF_Strip_Optional     :: u32(1 << 19)
CF_Unresolved         :: u32(1 << 20)
CF_Synthetic          :: CF_Synthetic_Property | CF_Synthetic_Method
CF_Discriminant       :: CF_Has_Non_Uniform_Type | CF_Has_Literal_Type
CF_Partial            :: CF_Read_Partial | CF_Write_Partial

// ---------------------------------------------------------------------------
// NodeCheckFlags

Node_Check_Flags :: distinct u32

NCF_Type_Checked                 :: Node_Check_Flags(1 << 0)
NCF_Lexical_This                 :: Node_Check_Flags(1 << 1)
NCF_Capture_This                 :: Node_Check_Flags(1 << 2)
NCF_Capture_New_Target           :: Node_Check_Flags(1 << 3)
NCF_Super_Instance               :: Node_Check_Flags(1 << 4)
NCF_Super_Static                 :: Node_Check_Flags(1 << 5)
NCF_Context_Checked              :: Node_Check_Flags(1 << 6)
NCF_Method_With_Super_Property_Access_In_Async :: Node_Check_Flags(1 << 7)
NCF_Method_With_Super_Property_Assignment_In_Async :: Node_Check_Flags(1 << 8)
NCF_Capture_Arguments            :: Node_Check_Flags(1 << 9)
NCF_Enum_Values_Computed         :: Node_Check_Flags(1 << 10)
NCF_Lexical_Module_Merges_With_Class :: Node_Check_Flags(1 << 11)
NCF_Loop_With_Captured_Block_Scoped_Binding :: Node_Check_Flags(1 << 12)
NCF_Contains_Captured_Block_Scope_Binding :: Node_Check_Flags(1 << 13)
NCF_Captured_Block_Scoped_Binding :: Node_Check_Flags(1 << 14)
NCF_Block_Scoped_Binding_In_Loop :: Node_Check_Flags(1 << 15)
NCF_Needs_Loop_Out_Parameter     :: Node_Check_Flags(1 << 16)
NCF_Assignments_Marked           :: Node_Check_Flags(1 << 17)
NCF_Contains_Constructor_Reference :: Node_Check_Flags(1 << 18)
NCF_Constructor_Reference        :: Node_Check_Flags(1 << 29)
NCF_Contains_Class_With_Private_Identifiers :: Node_Check_Flags(1 << 20)
NCF_Contains_Super_Property_In_Static_Initializer :: Node_Check_Flags(1 << 21)
NCF_In_Check_Identifier          :: Node_Check_Flags(1 << 22)
NCF_Partially_Type_Checked       :: Node_Check_Flags(1 << 23)
NCF_Lazy_Flags :: NCF_Super_Instance | NCF_Super_Static | NCF_Method_With_Super_Property_Access_In_Async |
	NCF_Method_With_Super_Property_Assignment_In_Async | NCF_Contains_Super_Property_In_Static_Initializer |
	NCF_Capture_Arguments | NCF_Contains_Captured_Block_Scope_Binding | NCF_Needs_Loop_Out_Parameter |
	NCF_Contains_Constructor_Reference | NCF_Constructor_Reference | NCF_Captured_Block_Scoped_Binding |
	NCF_Block_Scoped_Binding_In_Loop | NCF_Loop_With_Captured_Block_Scoped_Binding

// ---------------------------------------------------------------------------
// Other flag sets

Variance_Flags :: distinct u8
VF_Invariant     :: Variance_Flags(0)
VF_Covariant     :: Variance_Flags(1 << 0)
VF_Contravariant :: Variance_Flags(1 << 1)
VF_Bivariant     :: VF_Covariant | VF_Contravariant
VF_Independent   :: Variance_Flags(1 << 2)
VF_Variance_Mask :: VF_Invariant | VF_Covariant | VF_Contravariant | VF_Independent
VF_Unmeasurable  :: Variance_Flags(1 << 3)
VF_Unreliable    :: Variance_Flags(1 << 4)
VF_Allows_Structural_Fallback :: VF_Unmeasurable | VF_Unreliable

Element_Flags :: distinct u8
EF_Required :: Element_Flags(1 << 0)
EF_Optional :: Element_Flags(1 << 1)
EF_Rest     :: Element_Flags(1 << 2)
EF_Variadic :: Element_Flags(1 << 3)
EF_Fixed    :: EF_Required | EF_Optional
EF_Variable :: EF_Rest | EF_Variadic
EF_Non_Required :: EF_Optional | EF_Rest | EF_Variadic
EF_Non_Rest :: EF_Required | EF_Optional | EF_Variadic

Access_Flags :: distinct u32
AF_None :: Access_Flags(0)
AF_Include_Undefined :: Access_Flags(1 << 0)
AF_No_Index_Signatures :: Access_Flags(1 << 1)
AF_Writing :: Access_Flags(1 << 2)
AF_Cache_Symbol :: Access_Flags(1 << 3)
AF_Allow_Missing :: Access_Flags(1 << 4)
AF_Expression_Position :: Access_Flags(1 << 5)
AF_Report_Deprecated :: Access_Flags(1 << 6)
AF_Suppress_No_Implicit_Any_Error :: Access_Flags(1 << 7)
AF_Contextual :: Access_Flags(1 << 8)
AF_Persistent :: AF_Include_Undefined

Index_Flags :: distinct u8
IXF_None :: Index_Flags(0)
IXF_Strings_Only :: Index_Flags(1 << 0)
IXF_No_Index_Signatures :: Index_Flags(1 << 1)
IXF_No_Reducible_Check :: Index_Flags(1 << 2)

Signature_Flags :: distinct u16
SIGF_None :: Signature_Flags(0)
SIGF_Has_Rest_Parameter :: Signature_Flags(1 << 0)
SIGF_Has_Literal_Types :: Signature_Flags(1 << 1)
SIGF_Abstract :: Signature_Flags(1 << 2)
SIGF_Is_Inner_Call_Chain :: Signature_Flags(1 << 3)
SIGF_Is_Outer_Call_Chain :: Signature_Flags(1 << 4)
SIGF_Is_Untyped_Signature_In_JS_File :: Signature_Flags(1 << 5)
SIGF_Is_Non_Inferrable :: Signature_Flags(1 << 6)
SIGF_Is_Signature_Candidate_For_Overload_Failure :: Signature_Flags(1 << 7)
SIGF_Propagating_Flags :: SIGF_Has_Rest_Parameter | SIGF_Has_Literal_Types | SIGF_Abstract | SIGF_Is_Untyped_Signature_In_JS_File | SIGF_Is_Signature_Candidate_For_Overload_Failure
SIGF_Call_Chain_Flags :: SIGF_Is_Inner_Call_Chain | SIGF_Is_Outer_Call_Chain

Signature_Kind :: enum u8 { Call, Construct }

Inference_Priority :: distinct i32
IP_None :: Inference_Priority(0)
IP_Naked_Type_Variable :: Inference_Priority(1 << 0)
IP_Speculative_Tuple :: Inference_Priority(1 << 1)
IP_Substitute_Source :: Inference_Priority(1 << 2)
IP_Homomorphic_Mapped_Type :: Inference_Priority(1 << 3)
IP_Partial_Homomorphic_Mapped_Type :: Inference_Priority(1 << 4)
IP_Mapped_Type_Constraint :: Inference_Priority(1 << 5)
IP_Contravariant_Conditional :: Inference_Priority(1 << 6)
IP_Return_Type :: Inference_Priority(1 << 7)
IP_Literal_Keyof :: Inference_Priority(1 << 8)
IP_No_Constraints :: Inference_Priority(1 << 9)
IP_Always_Strict :: Inference_Priority(1 << 10)
IP_Max_Value :: Inference_Priority(1 << 11)
IP_Priority_Implies_Combination :: IP_Return_Type | IP_Mapped_Type_Constraint | IP_Literal_Keyof
IP_Circularity :: Inference_Priority(-1)

Inference_Flags :: distinct u8
IF_None :: Inference_Flags(0)
IF_No_Default :: Inference_Flags(1 << 0)
IF_Any_Default :: Inference_Flags(1 << 1)
IF_Skipped_Generic_Function :: Inference_Flags(1 << 2)

// Ternary: x & y picks the lesser in False < Unknown < Maybe < True, and
// x | y the greater.
Ternary :: distinct i32
T_False   :: Ternary(0)
T_Unknown :: Ternary(1)
T_Maybe   :: Ternary(3)
T_True    :: Ternary(-1)

// ---------------------------------------------------------------------------
// Types

Pseudo_Big_Int :: struct {
	negative:     bool,
	base10_value: string,
}

Literal_Value :: union {
	string,
	f64,
	Pseudo_Big_Int,
}

Type_Id :: u32

// Type: TypeScript's Type and its subinterfaces. Fields every kind of type
// may carry live here; kind-specific fields are in `data`.
Type :: struct {
	flags:                     Type_Flags,
	object_flags:              Object_Flags,
	id:                        Type_Id,
	symbol:                    ^Symbol,
	pattern:                   ^Node, // destructuring pattern represented by the type
	alias_symbol:              ^Symbol,
	alias_type_arguments:      []^Type,
	permissive_instantiation:  ^Type,
	restrictive_instantiation: ^Type,
	immediate_base_constraint: ^Type,
	widened:                   ^Type,
	// Freshable types (literals, enums, booleans) and fresh object literals
	fresh_type:                ^Type,
	regular_type:              ^Type,
	// InstantiableType and UnionOrIntersectionType
	resolved_base_constraint:  ^Type,
	resolved_index_type:       ^Type,
	resolved_string_index_type: ^Type,
	// ObjectType / ResolvedType members; nil until resolved
	resolved:                  ^Resolved_Members,
	caches:                    ^Type_Caches,
	data:                      Type_Data,
}

Resolved_Members :: struct {
	members:              ^Symbol_Table,
	properties:           []^Symbol,
	call_signatures:      []^Signature,
	construct_signatures: []^Signature,
	index_infos:          []^Index_Info,
	object_type_without_abstract_construct_signatures: ^Type,
}

// Type_Caches: rarely used per-type caches (iteration and promise types,
// synthetic default module types).
Type_Caches :: struct {
	iteration_types_of_generator_return_type:       ^Iteration_Types,
	iteration_types_of_async_generator_return_type: ^Iteration_Types,
	iteration_types_of_iterable:                    ^Iteration_Types,
	iteration_types_of_iterator:                    ^Iteration_Types,
	iteration_types_of_async_iterable:              ^Iteration_Types,
	iteration_types_of_async_iterator:              ^Iteration_Types,
	iteration_types_of_iterator_result:             ^Iteration_Types,
	promise_type_of_promise_constructor:            ^Type,
	promised_type_of_promise:                       ^Type,
	awaited_type_of_type:                           ^Type,
	synthetic_type:                                 ^Type,
	default_only_type:                              ^Type,
}

Iteration_Types :: struct {
	yield_type, return_type, next_type: ^Type,
}

Type_Data :: union {
	Intrinsic_Data,
	Literal_Data,
	Unique_Symbol_Data,
	Interface_Data,
	Reference_Data,
	Anonymous_Data,
	Mapped_Data,
	Evolving_Array_Data,
	Reverse_Mapped_Data,
	Union_Data,
	Type_Parameter_Data,
	Indexed_Access_Data,
	Index_Data,
	Conditional_Data,
	Template_Literal_Data,
	String_Mapping_Data,
	Substitution_Data,
}

Intrinsic_Data :: struct {
	intrinsic_name:       string,
	debug_intrinsic_name: string,
}

Literal_Data :: struct {
	value: Literal_Value,
}

Unique_Symbol_Data :: struct {
	escaped_name: string,
}

// Reference_Data: TypeReference (ObjectFlags.Reference).
Reference_Data :: struct {
	target:                      ^Type, // GenericType
	node:                        ^Node, // deferred type reference node
	mapper:                      ^Type_Mapper,
	resolved_type_arguments:     []^Type,
	resolved_type_arguments_set: bool,
	literal_type:                ^Type,
	cached_equivalent_base_type: ^Type,
	instantiations:              ^map[string]^Type, // DeferredTypeReference
}

// Interface_Data: InterfaceType, InterfaceTypeWithDeclaredMembers,
// GenericType and TupleType. A generic class or interface is also a
// reference to itself, hence the embedded Reference_Data.
Interface_Data :: struct {
	using ref:                     Reference_Data,
	type_parameters:               []^Type,
	outer_type_parameters:         []^Type,
	local_type_parameters:         []^Type,
	this_type:                     ^Type,
	resolved_base_constructor_type: ^Type,
	resolved_base_types:           []^Type,
	resolved_base_types_set:       bool,
	base_types_resolved:           bool,
	declared_properties:           []^Symbol,
	declared_call_signatures:      []^Signature,
	declared_construct_signatures: []^Signature,
	declared_index_infos:          []^Index_Info,
	declared_members_resolved:     bool,
	generic_instantiations:        map[string]^Type, // GenericType.instantiations
	variances:                     []Variance_Flags,
	tuple:                         ^Tuple_Info,
}

Tuple_Info :: struct {
	element_flags:                []Element_Flags,
	min_length:                   int,
	fixed_length:                 int,
	combined_flags:               Element_Flags,
	readonly:                     bool,
	labeled_element_declarations: []^Node,
}

// Anonymous_Data: AnonymousType and InstantiationExpressionType.
Anonymous_Data :: struct {
	target:         ^Type,
	mapper:         ^Type_Mapper,
	instantiations: ^map[string]^Type,
	node:           ^Node, // InstantiationExpressionType
}

Mapped_Data :: struct {
	using anon:            Anonymous_Data,
	declaration:           ^Node,
	type_parameter:        ^Type,
	constraint_type:       ^Type,
	name_type:             ^Type,
	template_type:         ^Type,
	modifiers_type:        ^Type,
	resolved_apparent_type: ^Type,
	contains_error:        bool,
}

Evolving_Array_Data :: struct {
	element_type:     ^Type,
	final_array_type: ^Type,
}

Reverse_Mapped_Data :: struct {
	source:          ^Type,
	mapped_type:     ^Type,
	constraint_type: ^Type,
}

// Union_Data: UnionType and IntersectionType.
Union_Data :: struct {
	types:                       []^Type,
	property_cache:              ^Symbol_Table,
	property_cache_without_object_function_property_augment: ^Symbol_Table,
	resolved_properties:         []^Symbol,
	resolved_properties_set:     bool,
	// UnionType
	resolved_reduced_type:       ^Type,
	origin:                      ^Type,
	key_property_name:           string,
	key_property_name_set:       bool,
	constituent_map:             ^map[Type_Id]^Type,
	array_fallback_signatures:   []^Signature,
	array_fallback_signatures_set: bool,
	// IntersectionType
	resolved_apparent_type:      ^Type,
	unique_literal_filled_instantiation: ^Type,
}

Type_Parameter_Data :: struct {
	constraint:            ^Type,
	default_type:          ^Type,
	target:                ^Type,
	mapper:                ^Type_Mapper,
	is_this_type:          bool,
	resolved_default_type: ^Type,
}

Indexed_Access_Data :: struct {
	object_type:            ^Type,
	index_type:             ^Type,
	access_flags:           Access_Flags,
	constraint:             ^Type,
	simplified_for_reading: ^Type,
	simplified_for_writing: ^Type,
}

Index_Data :: struct {
	type:        ^Type,
	index_flags: Index_Flags,
}

Conditional_Root :: struct {
	node:                  ^Node,
	check_type:            ^Type,
	extends_type:          ^Type,
	is_distributive:       bool,
	infer_type_parameters: []^Type,
	outer_type_parameters: []^Type,
	instantiations:        ^map[string]^Type,
	alias_symbol:          ^Symbol,
	alias_type_arguments:  []^Type,
}

Conditional_Data :: struct {
	root:                        ^Conditional_Root,
	check_type:                  ^Type,
	extends_type:                ^Type,
	resolved_true_type:          ^Type,
	resolved_false_type:         ^Type,
	resolved_inferred_true_type: ^Type,
	resolved_default_constraint: ^Type,
	resolved_constraint_of_distributive: ^Type,
	resolved_constraint_of_distributive_set: bool, // false is cached as set with nil
	mapper:                      ^Type_Mapper,
	combined_mapper:             ^Type_Mapper,
}

Template_Literal_Data :: struct {
	texts: []string, // always one element longer than types
	types: []^Type,
}

String_Mapping_Data :: struct {
	type: ^Type,
}

Substitution_Data :: struct {
	base_type:  ^Type,
	constraint: ^Type,
}

// ---------------------------------------------------------------------------
// Signatures, index infos, mappers

Type_Predicate_Kind :: enum u8 { This, Identifier, Asserts_This, Asserts_Identifier }

Type_Predicate :: struct {
	kind:            Type_Predicate_Kind,
	parameter_name:  string,
	parameter_index: int,
	type:            ^Type,
}

Signature :: struct {
	flags:                       Signature_Flags,
	declaration:                 ^Node,
	type_parameters:             []^Type,
	parameters:                  []^Symbol,
	this_parameter:              ^Symbol,
	resolved_return_type:        ^Type,
	resolved_type_predicate:     ^Type_Predicate, // no_type_predicate sentinel when none
	min_argument_count:          int,
	resolved_min_argument_count: int, // -1 until computed
	target:                      ^Signature,
	mapper:                      ^Type_Mapper,
	composite_signatures:        []^Signature,
	composite_kind:              Type_Flags,
	erased_signature_cache:      ^Signature,
	canonical_signature_cache:   ^Signature,
	base_signature_cache:        ^Signature,
	optional_call_signature_cache_inner: ^Signature,
	optional_call_signature_cache_outer: ^Signature,
	isolated_signature_type:     ^Type,
	instantiations:              ^map[string]^Signature,
}

Index_Info :: struct {
	key_type:    ^Type,
	type:        ^Type,
	is_readonly: bool,
	declaration: ^Node,
	components:  []^Node,
}

Type_Map_Kind :: enum u8 { Simple, Array, Deferred, Function, Composite, Merged }

Type_Mapper :: struct {
	kind:     Type_Map_Kind,
	source:   ^Type,
	target:   ^Type,
	sources:  []^Type,
	targets:  []^Type, // nil for Array kind: map every source to `any`
	deferred_targets: []Deferred_Target,
	func:     proc(c: ^Checker, data: rawptr, t: ^Type) -> ^Type,
	func_data: rawptr,
	mapper1:  ^Type_Mapper,
	mapper2:  ^Type_Mapper,
}

Deferred_Target :: struct {
	func: proc(c: ^Checker, data: rawptr) -> ^Type,
	data: rawptr,
}

Inference_Info :: struct {
	type_parameter:    ^Type,
	candidates:        [dynamic]^Type,
	contra_candidates: [dynamic]^Type,
	inferred_type:     ^Type,
	priority:          Inference_Priority,
	priority_set:      bool,
	top_level:         bool,
	is_fixed:          bool,
	implied_arity:     int, // -1 when unset
}

// Type_Comparer: a comparison callback with its context (TS closures).
Type_Comparer :: struct {
	func: proc(c: ^Checker, data: rawptr, s, t: ^Type, report_errors: bool) -> Ternary,
	data: rawptr,
}

Inference_Context :: struct {
	inferences:              [dynamic]^Inference_Info,
	signature:               ^Signature,
	flags:                   Inference_Flags,
	compare_types:           Type_Comparer,
	mapper:                  ^Type_Mapper,
	non_fixing_mapper:       ^Type_Mapper,
	return_mapper:           ^Type_Mapper,
	outer_return_mapper:     ^Type_Mapper,
	inferred_type_parameters: []^Type,
	intra_expression_inference_sites: [dynamic]Intra_Expression_Inference_Site,
}

Intra_Expression_Inference_Site :: struct {
	node: ^Node,
	type: ^Type,
}

Widening_Context :: struct {
	parent:              ^Widening_Context,
	property_name:       string,
	siblings:            []^Type,
	resolved_properties: []^Symbol,
}

// ---------------------------------------------------------------------------
// Links

Evaluator_Result :: struct {
	value:                   Evaluated_Value,
	is_syntactically_string: bool,
	resolved_other_files:    bool,
	has_external_references: bool,
}

Evaluated_Value :: union {
	string,
	f64,
}

Symbol_Links :: struct {
	immediate_target:     ^Symbol,
	alias_target:         ^Symbol,
	target:               ^Symbol,
	type:                 ^Type,
	write_type:           ^Type,
	name_type:            ^Type,
	unique_es_symbol_type: ^Type,
	declared_type:        ^Type,
	type_parameters:      []^Type,
	type_parameters_set:  bool,
	instantiations:       ^map[string]^Type,
	inferred_class_symbol: ^map[u32]^Symbol,
	mapper:               ^Type_Mapper,
	referenced:           bool,
	containing_type:      ^Type,
	left_spread:          ^Symbol,
	right_spread:         ^Symbol,
	synthetic_origin:     ^Symbol,
	is_discriminant_property: Maybe(bool),
	resolved_exports:     ^Symbol_Table,
	resolved_members:     ^Symbol_Table,
	exports_checked:      bool,
	type_parameters_checked: bool,
	is_declaration_with_colliding_name: Maybe(bool),
	originating_import:   ^Node,
	late_symbol:          ^Symbol,
	extended_containers:  []^Symbol,
	variances:            []Variance_Flags,
	deferral_constituents: []^Type,
	deferral_write_constituents: []^Type,
	deferral_parent:      ^Type,
	cjs_export_merged:    ^Symbol,
	type_only_declaration: ^Node,
	type_only_declaration_set: bool, // false is cached as set with nil
	type_only_export_star_map: ^map[string]^Node,
	type_only_export_star_name: string,
	is_constructor_declared_property: Maybe(bool),
	tuple_label_declaration: ^Node,
	filtered_index_symbol_cache: ^map[string]^Symbol,
	// MappedSymbolLinks / ReverseMappedSymbolLinks
	mapped_type:          ^Type,
	key_type:             ^Type,
	property_type:        ^Type,
	constraint_type:      ^Type,
}

Node_Links :: struct {
	skip_direct_inference:      bool,
	flags:                  Node_Check_Flags,
	calculated_flags:       Node_Check_Flags,
	resolved_type:          ^Type,
	resolved_signature:     ^Signature,
	resolved_symbol:        ^Symbol,
	resolved_symbol_set:    bool, // private identifier lookups cache misses too
	effects_signature:      ^Signature,
	enum_member_value:      Maybe(Evaluator_Result),
	is_visible:             Maybe(bool),
	contains_arguments_reference: Maybe(bool),
	has_reported_statement_in_ambient_context: bool,
	jsx_flags:              u8,
	resolved_jsx_element_attributes_type: ^Type,
	resolved_jsdoc_type:    ^Type,
	switch_types:           []^Type,
	jsx_namespace:          ^Symbol,
	jsx_namespace_set:      bool,
	jsx_implicit_import_container: ^Symbol,
	jsx_implicit_import_container_set: bool,
	jsx_fragment_type:      ^Type,
	context_free_type:      ^Type,
	deferred_nodes:         ^[dynamic]^Node, // insertion ordered set
	captured_block_scope_bindings: [dynamic]^Symbol,
	outer_type_parameters:  []^Type,
	outer_type_parameters_set: bool,
	is_exhaustive:          Maybe(int), // 0 while resolving, 1 false, 2 true
	declaration_requires_scope_change: Maybe(bool),
	decorator_signature:    ^Signature,
	spread_indices_set:     bool,
	spread_first, spread_last: int,
	parameter_initializer_contains_undefined: Maybe(bool),
	fake_scope_for_signature_declaration: u8, // 0 none, 1 params, 2 typeParams
	assertion_expression_type: ^Type,
	instantiation_expression_types: ^map[Type_Id]^Type,
	non_existent_prop_check_cache: ^map[string]struct{},
}

_ :: jsnum
