# Calendar and time controls

Use `import view;` and `import view/controls/calendar as dates;` to choose
a day or a time of day. The application supplies the displayed month, the
selection and the popup state. The controls use the Gregorian calendar for
all supported years. They do not read the clock or apply a time zone.

## Quick lookup

| Topic | Reference |
| --- | --- |
| Dates | [`Date`](#date) · [`valid_date`](#valid_date) · [`DateEvent`](#dateevent) |
| Choose a day | [`calendar`](#calendar) · [`date_picker`](#date_picker) |
| Choose a time | [`TimeOfDay`](#timeofday) · [`time_picker`](#time_picker) |

See [view composition](../../../docs/gui-design.md#compose-views),
[the ownership tutorial](../../../skills/some-lang/references/02-ownership.md),
[popovers](../builders.md#popover) and the
[interaction test](../tests/calendar.lang).

## Dates

### `Date`

Identify a day in the Gregorian calendar.

`struct Date { year: i64; month: i64; day: i64; }`

- `year` — Year from 1 through 9999.
- `month` — Month from 1 for January through 12 for December.
- `day` — One-based day of the month.

### `valid_date`

Check the year, month and day together.

`fn valid_date(value: Date) -> bool`

**Args**
- `value` — Date to check. Each field can contain any `i64`.

**Returns** — True for a supported date. February has 29 days in years
divisible by four, except in century years that are not divisible by 400.

**Example — check two century years**

```some-lang
import view/controls/calendar as dates;
import /fmt as fmt;

fn main() -> void {
    for (year in [1900, 2000]) {
        let leap_day = dates::Date { year: year, month: 2, day: 29 };
        @(fmt::println) { dates::valid_date(leap_day) };
    }
}
```

```output
false
true
```

### `DateEvent`

Report a request to browse a month, select a day or change the popup state.

`enum DateEvent { Open, Dismiss, Month(i64, i64), Select(Date) }`

- `Open` — Show the calendar in a date picker.
- `Dismiss` — Close the popup without changing the selection.
- `Month(year, month)` — Show the requested month. The selection stays
  in the model.
- `Select(date)` — Select the complete date. The date can belong to
  an adjacent month. Update the displayed month if needed. Close the
  popup if the application uses a date picker.

## Choose a day

### `calendar`

Build a month heading, weekday labels and six weeks of day buttons.

`fn calendar(year: i64, month: i64, selected: Option<Date>) -> Layout<DateEvent>`

**Args**
- `year` — Displayed year from 1 through 9999.
- `month` — Displayed month from 1 through 12.
- `selected` — Date to mark, or `Option::None`. An invalid date or a
  date outside the displayed grid leaves all days unchecked.

**Returns** — A full-width calendar. Each week starts on Monday.
The first and last rows can include days from adjacent months.
Dates outside the supported years leave blank cells. The heading
disables navigation past each limit. Each day button has a complete
`YYYY-MM-DD` accessible name.

Use the single arrows to request the preceding or following month.
Use the double arrows to request the preceding or following year.
Tab moves between buttons. In the day grid, Left and Right move focus
by one day. Up and Down move focus by one week. Home and End move to
the first and last available days in the grid. Enter or Space activates
the focused button.

**Failure** — A year or month outside its supported range aborts
construction.

**Example — show a leap day**

The four heading buttons and 42 days each have one activation binding.

```some-lang
import view;
import view/controls/calendar as dates;
import /fmt as fmt;

fn main() -> void {
    let day = dates::Date { year: 2024, month: 2, day: 29 };
    let month = dates::calendar(day.year, day.month, Option::Some(day)).into_view();
    @(fmt::println) { len(&month.bindings[..]) };
}
```

```output
46
```

### `date_picker`

Show a button that opens an anchored calendar.

```text
fn date_picker(label: &[u8], year: i64, month: i64, selected: Option<Date>,
    open: bool) -> View<DateEvent>
```

**Args**
- `label` — UTF-8 accessible name and placeholder. The button copies
  the label.
- `year` — Year to display in the popup, from 1 through 9999.
- `month` — Month to display in the popup, from 1 through 12.
- `selected` — Selected date, or `Option::None`. A missing or invalid
  date displays the placeholder.
- `open` — Show the popup when true.

**Returns** — A full-width trigger with an optional popup.
The trigger displays a valid selection as `YYYY-MM-DD`. The popup
requests focus on the selected day when visible. A short window can
scroll to other days. Escape and an outside press send
[`Dismiss`](#dateevent). Closing the popup restores focus to the
trigger.

**Failure** — An unsupported year or month aborts construction even
when the popup is closed.

**Example — handle a selection from an adjacent month**

```some-lang
import view;
import view/controls/calendar as dates;
import /fmt as fmt;

struct Booking { year: i64; month: i64; day: Option<dates::Date>; open: bool; }

fn update(m: &mut Booking, event: dates::DateEvent) -> void {
    match (event) {
        dates::DateEvent::Open => { (*m).open = true; },
        dates::DateEvent::Dismiss => { (*m).open = false; },
        dates::DateEvent::Month(y, n) => { (*m).year = y; (*m).month = n; },
        dates::DateEvent::Select(day) => {
            (*m).year = day.year;
            (*m).month = day.month;
            (*m).day = Option::Some(day);
            (*m).open = false;
        },
    }
}

fn main() -> void {
    let @m = Booking { year: 2026, month: 12, day: Option::None, open: true };
    let day = dates::Date { year: 2027, month: 1, day: 2 };
    update(&mut m, dates::DateEvent::Select(day));
    let field = dates::date_picker("Departure", m.year, m.month, m.day, m.open);
    @(fmt::println) { "{} {} {}", m.year, m.month, m.open };
}
```

```output
2027 1 false
```

## Choose a time

### `TimeOfDay`

Represent a time on a 24-hour clock at minute precision.

`struct TimeOfDay { hour: i64; minute: i64; }`

- `hour` — Hour from 0 through 23.
- `minute` — Minute from 0 through 59.

### `time_picker`

Build two numeric steppers with a colon between the two-digit values.

`fn time_picker(label: &[u8], current: TimeOfDay) -> View<TimeOfDay>`

**Args**
- `label` — Borrowed UTF-8 prefix for the two accessible names. The
  control copies the prefix and appends `Hours` or `Minutes`.
- `current` — Model time. The control clamps each part to its own range.

**Returns** — A full-width row. Each change sends the complete time.
Each step changes only the active part by one hour or one minute.
The controls stop at their limits. Tab moves between the parts.
Use the step buttons, arrow keys, Home or End to adjust the value.

**Example — map a time into an application message**

```some-lang
import view;
import view/controls/calendar as dates;
import /fmt as fmt;

enum Msg { Departure(dates::TimeOfDay) }

fn main() -> void {
    let start = dates::TimeOfDay { hour: 8, minute: 5 };
    let field = dates::time_picker("Departure", start).map(|time| Msg::Departure(time));
    @(fmt::println) { len(&field.bindings[..]) };
}
```

```output
1
```
