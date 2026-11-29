package checker

// TypeFormatFlags (TFF_), SymbolFormatFlags (SFF_), MinArgumentCountFlags (MACF_).

Type_Format_Flags :: distinct u32
TFF_None                                  :: Type_Format_Flags(0)
TFF_No_Truncation                         :: Type_Format_Flags(1 << 0)
TFF_Write_Array_As_Generic_Type           :: Type_Format_Flags(1 << 1)
TFF_Generate_Names_For_Shadowed_Type_Params :: Type_Format_Flags(1 << 2)
TFF_Use_Structural_Fallback               :: Type_Format_Flags(1 << 3)
TFF_In_Object_Type_Literal                :: Type_Format_Flags(1 << 4)
TFF_Write_Type_Arguments_Of_Signature     :: Type_Format_Flags(1 << 5)
TFF_Use_Fully_Qualified_Type              :: Type_Format_Flags(1 << 6)
TFF_Suppress_Any_Return_Type              :: Type_Format_Flags(1 << 8)
TFF_Multiline_Object_Literals             :: Type_Format_Flags(1 << 10)
TFF_Write_Class_Expression_As_Type_Literal :: Type_Format_Flags(1 << 11)
TFF_Use_Type_Of_Function                  :: Type_Format_Flags(1 << 12)
TFF_Omit_Parameter_Modifiers              :: Type_Format_Flags(1 << 13)
TFF_Use_Alias_Defined_Outside_Current_Scope :: Type_Format_Flags(1 << 14)
TFF_Add_Undefined                         :: Type_Format_Flags(1 << 17)
TFF_Write_Arrow_Style_Signature           :: Type_Format_Flags(1 << 18)
TFF_In_Array_Type                         :: Type_Format_Flags(1 << 19)
TFF_Allow_Unique_ES_Symbol_Type           :: Type_Format_Flags(1 << 20)
TFF_In_Element_Type                       :: Type_Format_Flags(1 << 21)
TFF_In_First_Type_Argument                :: Type_Format_Flags(1 << 22)
TFF_In_Type_Alias                         :: Type_Format_Flags(1 << 23)
TFF_Omit_This_Parameter                   :: Type_Format_Flags(1 << 25)
TFF_Use_Single_Quotes_For_String_Literal_Type :: Type_Format_Flags(1 << 28)
TFF_No_Type_Reduction                     :: Type_Format_Flags(1 << 29)
TFF_Declaration_Emit                      :: Type_Format_Flags(1 << 30) // internal: the node builder as used by declaration emit

Symbol_Format_Flags :: distinct u32
SFF_None                                :: Symbol_Format_Flags(0)
SFF_Write_Type_Parameters_Or_Arguments  :: Symbol_Format_Flags(1 << 0)
SFF_Use_Only_External_Aliasing          :: Symbol_Format_Flags(1 << 1)
SFF_Allow_Any_Node_Kind                 :: Symbol_Format_Flags(1 << 2)
SFF_Use_Alias_Defined_Outside_Current_Scope :: Symbol_Format_Flags(1 << 3)
SFF_Write_Computed_Props                :: Symbol_Format_Flags(1 << 4)
SFF_Do_Not_Include_Symbol_Chain         :: Symbol_Format_Flags(1 << 5)

Min_Argument_Count_Flags :: distinct u8
MACF_None                       :: Min_Argument_Count_Flags(0)
MACF_Strong_Arity_For_Untyped_JS :: Min_Argument_Count_Flags(1 << 0)
MACF_Void_Is_Non_Optional       :: Min_Argument_Count_Flags(1 << 1)
